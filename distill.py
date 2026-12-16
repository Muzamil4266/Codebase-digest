#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
distill.py - deterministic whole-project distiller.

Turns a project (any size, any folder depth, one or many languages) into ONE compact,
code-shaped digest that an AI can read instead of the full source:
  * Layer 0 - FEATURE CATALOG first (what the software is for: README, manifests, UI text, routes, CLI flags,
              permissions, file formats), then the project map: layout, entry points, ranked key modules,
              import cycles, cross-language links (FFI / subprocess / HTTP / shared files), external deps.
  * Layer 1 - one skeleton per module, written in that module's own language:
              imports, classes, signatures, constants, with every function body replaced by
              facts (line range, calls, side effects, raises, attributes written).
  * Layer 2 - real source of the most important functions (ranked by importance, within the size limit).
Nothing is summarised in English by a model: every line is derived by parsing the code,
and the output is byte-identical on every run for the same input.

USAGE (Windows cmd):
    (output is capped at 150 KB by default; raise/lower with --max-kb N, 0 = no limit)
    python distill.py                       (no argument: opens a folder picker, then shows a progress window)
    python distill.py C:\\path\\to\\project   (writes <project>\\<project>.digest.txt, with a progress bar)
    python distill.py C:\\path\\to\\project -o digest.txt --budget 60000
    python distill.py --selftest

Python files are parsed with the built-in `ast` module (no install needed).
Other languages use tree-sitter; without it they fall back to a weaker regex scanner:
    pip install tree-sitter tree-sitter-javascript tree-sitter-typescript tree-sitter-c tree-sitter-cpp tree-sitter-java tree-sitter-kotlin tree-sitter-go tree-sitter-rust tree-sitter-c-sharp
"""
from __future__ import annotations

import argparse
import ast
import copy
import fnmatch
import hashlib
import heapq
import importlib
import json
import os
import re
import shutil
import sys
import tempfile
import threading
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from concurrent.futures import TimeoutError as FuturesTimeout
from dataclasses import dataclass, field, replace
from typing import Callable, Dict, Iterable, List, Optional, Set, Tuple

VERSION = "1.0"

# =============================================================================
# constants
# =============================================================================

DEFAULT_IGNORE_DIRS = {
    ".git", ".hg", ".svn", ".idea", ".vscode", ".vs", "__pycache__", "node_modules",
    "bower_components", ".venv", "venv", "virtualenv", "site-packages", ".tox", ".nox",
    ".mypy_cache", ".pytest_cache", ".ruff_cache", ".gradle", ".dart_tool", ".next",
    ".nuxt", ".cache", "coverage", "htmlcov", ".eggs", "dist", "build", "out", "target",
    "obj", "Pods", "DerivedData", ".expo", ".parcel-cache", ".turbo",
}
IGNORE_FILE_GLOBS = [
    "*.min.js", "*.min.css", "*.bundle.js", "*.map", "*.pyc", "*.pyo", "package-lock.json",
    "yarn.lock", "pnpm-lock.yaml", "Cargo.lock", "poetry.lock", "Pipfile.lock",
    "composer.lock", "gradle.lockfile", "*.egg-info", "*.digest.txt",
]

EXT_LANG = {
    ".py": "python", ".pyw": "python", ".pyi": "python",
    ".js": "javascript", ".jsx": "javascript", ".mjs": "javascript", ".cjs": "javascript",
    ".ts": "typescript", ".mts": "typescript", ".cts": "typescript", ".tsx": "tsx",
    ".c": "c", ".h": "c_or_cpp",
    ".cc": "cpp", ".cpp": "cpp", ".cxx": "cpp", ".c++": "cpp", ".hpp": "cpp", ".hh": "cpp",
    ".hxx": "cpp", ".ipp": "cpp", ".inl": "cpp",
    ".java": "java", ".kt": "kotlin", ".kts": "kotlin", ".go": "go", ".rs": "rust",
    ".cs": "c_sharp", ".rb": "ruby", ".php": "php", ".swift": "swift", ".scala": "scala",
    ".lua": "lua", ".dart": "dart", ".sh": "bash", ".bash": "bash", ".bat": "batch",
    ".cmd": "batch", ".ps1": "powershell", ".pl": "perl", ".groovy": "groovy",
    ".sql": "sql", ".r": "r", ".zig": "zig", ".ex": "elixir", ".exs": "elixir",
    ".hs": "haskell", ".jl": "julia", ".vb": "vb", ".m": "objc", ".mm": "objc",
}
# (module, factory) of the per-language tree-sitter wheel
TS_PACKAGES = {
    "javascript": ("tree_sitter_javascript", "language"),
    "typescript": ("tree_sitter_typescript", "language_typescript"),
    "tsx": ("tree_sitter_typescript", "language_tsx"),
    "c": ("tree_sitter_c", "language"),
    "cpp": ("tree_sitter_cpp", "language"),
    "java": ("tree_sitter_java", "language"),
    "kotlin": ("tree_sitter_kotlin", "language"),
    "go": ("tree_sitter_go", "language"),
    "rust": ("tree_sitter_rust", "language"),
    "c_sharp": ("tree_sitter_c_sharp", "language"),
    "ruby": ("tree_sitter_ruby", "language"),
    "php": ("tree_sitter_php", "language_php"),
    "swift": ("tree_sitter_swift", "language"),
    "scala": ("tree_sitter_scala", "language"),
    "lua": ("tree_sitter_lua", "language"),
    "bash": ("tree_sitter_bash", "language"),
    "dart": ("tree_sitter_dart", "language"),
}
COMMENT_LEADER = {"python": "#", "ruby": "#", "bash": "#", "batch": "REM", "powershell": "#",
                  "perl": "#", "r": "#", "elixir": "#", "julia": "#", "lua": "--", "sql": "--",
                  "haskell": "--"}
NATIVE_EXT = (".dll", ".so", ".dylib", ".pyd", ".node", ".exe", ".a", ".lib", ".wasm", ".jar", ".aar")
SOURCE_REF_EXT = {".json", ".yaml", ".yml", ".toml", ".ini", ".cfg", ".conf", ".xml", ".csv", ".tsv",
                  ".txt", ".db", ".sqlite", ".sqlite3", ".sql", ".proto", ".html", ".htm", ".css",
                  ".bat", ".cmd", ".sh", ".ps1", ".exe", ".dll", ".so", ".dylib", ".pyd", ".node",
                  ".wasm", ".jar", ".pem", ".env", ".md"} | set(EXT_LANG)
MAX_FACT_ITEMS = 12


# =============================================================================
# small utilities
# =============================================================================

def lp(path: str) -> str:
    """Windows extended-length path (avoids the 260 char MAX_PATH limit)."""
    if os.name != "nt":
        return path
    path = os.path.abspath(path)
    if path.startswith("\\\\?\\") or len(path) < 240:
        return path
    if path.startswith("\\\\"):
        return "\\\\?\\UNC\\" + path[2:]
    return "\\\\?\\" + path


def collapse(s: str) -> str:
    return " ".join(s.split())


def clip(s: str, n: int) -> str:
    s = collapse(s)
    return s if len(s) <= n else s[: max(0, n - 3)] + "..."


def est_tokens(s: str) -> int:
    return (len(s) + 3) // 4


def first_line(s: str, n: int = 110) -> str:
    for ln in (s or "").strip().splitlines():
        ln = ln.strip()
        if ln:
            return clip(ln, n)
    return ""


def summarize(text: str, n: int = 110) -> str:
    """First sentence of the first paragraph, single line, at most n chars."""
    text = (text or "").strip()
    if not text:
        return ""
    para = re.split(r"\n\s*\n", text, maxsplit=1)[0]
    t = collapse(para)
    m = re.search(r"(?<=[A-Za-z0-9)\]`\"'])[.!?](?=\s|$)", t)
    if m and m.end() <= n + 40:
        t = t[: m.end()]
    return clip(t, n)


def uniq_sorted(it: Iterable[str]) -> List[str]:
    return sorted(set(x for x in it if x))


def more(items: List[str], n: int = MAX_FACT_ITEMS) -> str:
    if len(items) <= n:
        return ", ".join(items)
    return ", ".join(items[:n]) + f", +{len(items) - n} more"


# =============================================================================
# data model
# =============================================================================

@dataclass
class Sym:
    kind: str                       # class struct interface enum trait namespace impl object func method var const field macro type
    name: str
    sig: str = ""
    line: int = 0
    end: int = 0
    doc: str = ""
    decos: List[str] = field(default_factory=list)
    children: List["Sym"] = field(default_factory=list)
    calls: List[str] = field(default_factory=list)       # raw callee names (sorted, unique)
    effects: List[str] = field(default_factory=list)     # side-effect tags
    raises: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)       # async, generator, global-write X ...
    writes: List[str] = field(default_factory=list)      # self.<attr> assigned inside this function
    has_body: bool = True
    exported: bool = False
    access: str = ""
    value: str = ""
    qual: str = ""
    links: List[str] = field(default_factory=list)       # resolved internal calls "path:Qual"
    ext_uses: List[str] = field(default_factory=list)    # external API calls


@dataclass
class Imp:
    spec: str
    names: List[str] = field(default_factory=list)
    level: int = 0
    alias: str = ""
    kind: str = "import"
    line: int = 0
    typing_only: bool = False
    text: str = ""
    star: bool = False


@dataclass
class TextFacts:
    lits: Set[str] = field(default_factory=set)          # distinctive identifier-like literals
    refs: Set[str] = field(default_factory=set)          # file-like literals
    proc: Set[str] = field(default_factory=set)          # literals passed to process-spawn calls
    routes_def: Set[str] = field(default_factory=set)
    routes_use: Set[str] = field(default_factory=set)
    ffi: bool = False
    ffi_ev: str = ""
    native_defs: Set[str] = field(default_factory=set)   # PYBIND11_MODULE(x) / NODE_MODULE(x) ...
    exports: Set[str] = field(default_factory=set)       # names registered via .def("name", ...)
    cli: Set[str] = field(default_factory=set)           # command-line flags / subcommands with their help text
    ui: Set[str] = field(default_factory=set)            # human-readable UI labels (buttons, titles, menu items)
    screens: Set[str] = field(default_factory=set)       # screen / navigation names
    fmts: Set[str] = field(default_factory=set)          # file formats named in string literals (.pdf, .onnx ...)


@dataclass
class Module:
    path: str
    lang: str
    lines: int = 0
    doc: str = ""
    mode: str = "ast"               # ast | ts | regex
    syms: List[Sym] = field(default_factory=list)
    imports: List[Imp] = field(default_factory=list)
    pkg: str = ""
    entry: List[str] = field(default_factory=list)
    top_calls: List[str] = field(default_factory=list)
    stmts: List[Tuple[int, str]] = field(default_factory=list)   # module-level executable statements (first line)
    unrec: Dict[str, int] = field(default_factory=dict)
    notes: List[str] = field(default_factory=list)
    text: TextFacts = field(default_factory=TextFacts)
    exports_all: List[str] = field(default_factory=list)
    # filled by resolution
    deps: Dict[str, int] = field(default_factory=dict)
    externals: Counter = field(default_factory=Counter)
    py_alias: Dict[str, str] = field(default_factory=dict)
    py_from: Dict[str, Tuple[str, str]] = field(default_factory=dict)
    py_ext_alias: Dict[str, str] = field(default_factory=dict)
    partial: bool = False


@dataclass
class Link:
    src: str
    dst: str
    kind: str                        # native-lib subprocess file http shared-name ffi-call
    evidence: str = ""
    src_sym: str = ""
    dst_sym: str = ""


def walk_syms(syms: List[Sym], prefix: str = "") -> Iterable[Tuple[str, Sym]]:
    for s in syms:
        q = f"{prefix}.{s.name}" if prefix else s.name
        yield q, s
        if s.children:
            yield from walk_syms(s.children, q)


# =============================================================================
# discovery (iterative walk: no recursion limit, symlink-safe, Windows long paths)
# =============================================================================

@dataclass
class FileRec:
    rel: str
    abs: str
    lang: str
    size: int


class GitIgnore:
    """Tiny .gitignore subset: names, globs, anchored paths, trailing '/' (no negation)."""

    def __init__(self, text: str):
        self.rules: List[Tuple[str, bool, bool]] = []
        for raw in text.splitlines():
            line = raw.strip()
            if not line or line.startswith("#") or line.startswith("!"):
                continue
            dir_only = line.endswith("/")
            line = line.rstrip("/")
            anchored = "/" in line
            line = line.lstrip("/")
            if line:
                self.rules.append((line, dir_only, anchored))

    def ignored(self, rel: str, name: str, is_dir: bool) -> bool:
        for pat, dir_only, anchored in self.rules:
            if dir_only and not is_dir:
                continue
            if fnmatch.fnmatchcase(rel if anchored else name, pat):
                return True
        return False


@dataclass
class Discovery:
    files: List[FileRec]
    all_files: Dict[str, int]
    skipped: List[Tuple[str, str]]
    other_ext: Counter
    dirs: Dict[str, int]


def discover(root: str, extra_ignore: List[str], use_default_ignore: bool, use_gitignore: bool,
             include_hidden: bool, max_bytes: int, follow_links: bool,
             on_dir: Optional[Callable[[int], None]] = None,
             only: Optional[Set[str]] = None) -> Discovery:
    """only: if given, the root-relative ('/'-separated) files to keep; everything else is left out."""
    root = os.path.abspath(root)
    gi = None
    if use_gitignore:
        try:
            with open(lp(os.path.join(root, ".gitignore")), "r", encoding="utf-8", errors="replace") as fh:
                gi = GitIgnore(fh.read())
        except OSError:
            gi = None
    ignore_dirs = set(extra_ignore)
    if use_default_ignore:
        ignore_dirs |= DEFAULT_IGNORE_DIRS
    files: List[FileRec] = []
    all_files: Dict[str, int] = {}
    skipped: List[Tuple[str, str]] = []
    other_ext: Counter = Counter()
    dirs: Dict[str, int] = {}
    seen_real: Set[str] = set()
    stack: List[Tuple[str, str]] = [(root, "")]
    while stack:
        d, drel = stack.pop()
        try:
            real = os.path.realpath(lp(d))
        except OSError:
            real = d
        if real in seen_real:
            continue
        seen_real.add(real)
        if on_dir:
            on_dir(len(all_files))
        try:
            entries = sorted(os.scandir(lp(d)), key=lambda e: e.name)
        except OSError:
            skipped.append((drel or ".", "unreadable-dir"))
            continue
        subdirs: List[Tuple[str, str]] = []
        for e in entries:
            name = e.name
            rel = f"{drel}/{name}" if drel else name
            try:
                is_link = e.is_symlink()
                is_dir = e.is_dir(follow_symlinks=follow_links)
            except OSError:
                skipped.append((rel, "unreadable"))
                continue
            if is_link and not follow_links:
                skipped.append((rel, "symlink"))
                continue
            if not include_hidden and name.startswith(".") and name not in (".gitignore",):
                continue
            if is_dir:
                if name in ignore_dirs or any(fnmatch.fnmatchcase(name, g) for g in IGNORE_FILE_GLOBS):
                    continue
                if gi and gi.ignored(rel, name, True):
                    continue
                subdirs.append((os.path.join(d, name), rel))
                continue
            if any(fnmatch.fnmatchcase(name, g) for g in IGNORE_FILE_GLOBS):
                continue
            if gi and gi.ignored(rel, name, False):
                continue
            try:
                size = e.stat().st_size
            except OSError:
                skipped.append((rel, "unreadable"))
                continue
            if only is not None and rel not in only:
                continue
            all_files[rel] = size
            dirs[drel] = dirs.get(drel, 0) + 1
            ext = os.path.splitext(name)[1].lower()
            lang = EXT_LANG.get(ext)
            if lang is None:
                other_ext[ext or name] += 1
                continue
            if size > max_bytes:
                skipped.append((rel, f"too-large({size // 1024}KB)"))
                continue
            files.append(FileRec(rel, os.path.join(d, name), lang, size))
        for sd in reversed(subdirs):
            stack.append(sd)
    # .h is C or C++: decide per project
    has_cpp = any(f.lang == "cpp" for f in files)
    for f in files:
        if f.lang == "c_or_cpp":
            f.lang = "cpp" if has_cpp else "c"
    files.sort(key=lambda f: f.rel)
    skipped.sort()
    return Discovery(files, all_files, skipped, other_ext, dirs)


# =============================================================================
# textual cross-file facts (string literals, routes, process spawns, FFI loaders)
# =============================================================================

STR_RE = re.compile(r'''(?:[rRbBfFuU]{0,2})(?:"((?:[^"\\\n]|\\.){1,200})"|'((?:[^'\\\n]|\\.){1,200})')''')
IDENT_LIT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{5,59}$")
FILE_LIT_RE = re.compile(r"^[\w\-./\\:]{2,160}\.[A-Za-z0-9]{1,6}$")
PROC_RE = re.compile(
    r"\b(?:subprocess\.(?:run|Popen|call|check_output|check_call)|os\.(?:system|popen|startfile|spawn\w*|exec\w*)"
    r"|child_process\.\w+|exec|execSync|spawn|spawnSync|execFile|execFileSync|fork"
    r"|Runtime\.getRuntime\(\)\.exec|ProcessBuilder|exec\.Command|Command::new|system|popen"
    r"|ShellExecute\w*|CreateProcess\w*|Process\.Start)\s*\(")
FFI_RE = re.compile(
    r"\b(ctypes|CDLL|WinDLL|LoadLibrary|cdll|windll|cffi|dlopen|System\.loadLibrary|System\.load|koffi|ffi-napi|"
    r"NativeLibrary|DllImport|JNIEXPORT|process\.dlopen|ffi\.Library|libloading|NativeModules|requireNativeComponent)\b")
ROUTE_DEF_RE = re.compile(
    r"""(?:\.(?:route|get|post|put|delete|patch|all|head|options|HandleFunc|Handle|add_url_rule|add_api_route)"""
    r"""|@(?:Get|Post|Put|Delete|Patch|Request|Route)Mapping)\s*\(\s*(?:path\s*=\s*|value\s*=\s*)?['"](/[^'"\s]*)['"]""")
ROUTE_USE_RE = re.compile(
    r"""(?:fetch|axios(?:\.\w+)?|requests\.(?:get|post|put|delete|patch|request)|httpx\.\w+|http\.(?:get|post|Get|Post)"""
    r"""|\$\.(?:get|post|ajax|getJSON)|ky\.\w+|got\.\w+|urlopen|session\.(?:get|post|put|delete)|client\.(?:get|post|put|delete)"""
    r""")\s*\(\s*[`'"]([^`'"\s]*)[`'"]""")
NATIVE_DEF_RE = re.compile(r"\b(?:PYBIND11_MODULE|BOOST_PYTHON_MODULE|NODE_MODULE|NAPI_MODULE|NAPI_MODULE_INIT|PyInit_)\s*\(?\s*(\w+)")
PYINIT_RE = re.compile(r"\bPyInit_(\w+)")
EXPORT_DEF_RE = re.compile(r'\.def\(\s*"(\w+)"')
BRIDGE_RE = re.compile(r"\b(?:NativeModules|requireNativeComponent|TurboModuleRegistry\.\w+)[.(]\s*['\"]?(\w{5,})")
NATIVE_NAME_RE = re.compile(r"\.(?:dll|so|dylib|pyd|node|exe|wasm|jar|aar)(?:\.\d+)*$", re.I)


# ---- facts that describe what the software DOES for a user (CLI flags, UI labels, screens, file formats)
FMT_EXTS = frozenset(
    "pdf png jpg jpeg gif webp svg bmp tif tiff ico heic mp3 wav ogg flac aac m4a mp4 mkv avi mov webm txt md csv tsv "
    "json xml yaml yml toml html htm docx doc xlsx xls pptx ppt epub rtf zip tar gz 7z rar onnx pt pth h5 pb tflite gguf "
    "safetensors apk ipa db sqlite sql log ini cfg dll exe so wasm".split())
FMT_LIT_RE = re.compile(r"^\*?\.([A-Za-z0-9]{2,10})$")
CLI_CALL_RE = re.compile(r"(add_argument|add_parser|requiredOption|\boption|\bcommand)\s*\(")
FLAG_RE = re.compile(r"""['"](-{1,2}[A-Za-z][\w-]*)['"]""")
HELP_RE = re.compile(r"""\b(?:help|description|desc)\s*=\s*(?:_\()?\s*['"]([^'"\n]{3,100})['"]""")
CMDR_FLAG_RE = re.compile(r"""^\s*['"](-[^'"\n]{1,40})['"]\s*,\s*['"]([^'"\n]{3,100})['"]""")
LIT2_RE = re.compile(r"""^\s*['"][^'"\n]+['"]\s*,\s*['"]([^'"\n]{4,100})['"]""")
FIRST_LIT_RE = re.compile(r"""^\s*['"]([\w:. -]{2,40})['"]""")
DESC_CALL_RE = re.compile(r"""\.description\(\s*['"]([^'"\n]{3,100})['"]""")
CLICK_CMD_RE = re.compile(r"@\w+\.command\([^)\n]*\)\s*\n(?:\s*@[^\n]+\n)*\s*(?:async\s+)?def\s+(\w+)")
COBRA_RE = re.compile(r'Use:\s*"([^"\n]{1,40})"\s*,\s*(?:\n\s*)?(?:Aliases:[^\n]*\n\s*)?Short:\s*"([^"\n]{3,100})"')
UI_PROP_RE = re.compile(
    r"""\b(?:title|label|placeholder|tooltip|headerTitle|tabBarLabel|accessibilityLabel|aria-label|caption|subtitle|hint)"""
    r"""\s*[=:]\s*\{?\s*['"]([^'"\n]{3,60})['"]|[(,]\s*text\s*=\s*['"]([^'"\n]{3,60})['"]"""
    r"""|<[A-Za-z][\w.]*\b[^<>\n]{0,120}?\btext\s*=\s*\{?\s*['"]([^'"\n]{3,60})['"]""")
UI_CALL_RE = re.compile(
    r"""\b(?:Text|Button|TextButton|ElevatedButton|OutlinedButton|FloatingActionButton|Label|Toggle|Switch|NavigationLink|"""
    r"""Tab|TabItem|ListTile|AppBar|Tooltip|SnackBar|Chip|QPushButton|QLabel|QAction|QCheckBox|QRadioButton|QGroupBox|"""
    r"""MenuItem|ToolStripMenuItem|JButton|JLabel|JMenuItem|setText|setTitle|setWindowTitle|setLabel|setHint|title|"""
    r"""add_command|add_cascade|add_checkbutton|showToast|showDialog|alert|showinfo|showwarning|showerror|askyesno)"""
    r"""\s*\(\s*(?:[\w.]+\s*,\s*)?['"]([^'"\n]{3,60})['"]""")
UI_JSX_RE = re.compile(r">\s*([A-Z][A-Za-z0-9 ,.'!?&/-]{2,50}?)\s*</")
SCREEN_RE = re.compile(r"""<\w+(?:\.\w+)?\.Screen\b[^>]{0,200}?\bname\s*=\s*\{?\s*['"]([^'"\n]{2,40})['"]""")
NAV_RE = re.compile(r"""\b(?:navigate|pushNamed)\s*\(\s*['"]([A-Z][\w ]{2,39})['"]""")
UI_JSX_LANGS = frozenset({"javascript", "typescript", "tsx", "dart"})


def _call_args(text: str, pos: int, limit: int = 420) -> str:
    """Text of a call's argument list, starting just after its '(' (bounded; approximate on purpose)."""
    depth, i, end = 1, pos, min(len(text), pos + limit)
    while i < end:
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return text[pos:i]
        i += 1
    return text[pos:end]


def cli_facts(text: str, out: Set[str]) -> None:
    n = 0
    for m in CLI_CALL_RE.finditer(text):
        kind = m.group(1)
        args = _call_args(text, m.end())
        if kind in ("add_parser", "command"):
            nm = FIRST_LIT_RE.match(args)
            if not nm:
                continue
            h = HELP_RE.search(args)
            if h is None and kind == "command":
                tail = m.end() + len(args)
                h = DESC_CALL_RE.search(text[tail: tail + 240])
                if h is None:
                    continue
            out.add(f"cmd {nm.group(1)}" + (f": {h.group(1)}" if h else ""))
        else:
            cf = CMDR_FLAG_RE.match(args)
            if cf:
                out.add(f"{cf.group(1)}: {cf.group(2)}")
            else:
                flags = FLAG_RE.findall(args)
                if not flags:
                    continue
                h = HELP_RE.search(args) or LIT2_RE.match(args)
                out.add("/".join(flags[:3]) + (f": {h.group(1)}" if h else ""))
        n += 1
        if n >= 60:
            break
    for m in CLICK_CMD_RE.finditer(text):
        out.add("cmd " + m.group(1))
    for m in COBRA_RE.finditer(text):
        out.add(f"cmd {m.group(1)}: {m.group(2)}")


def ui_ok(s: str) -> bool:
    """Does this string look like text a person reads (button, title, menu item) rather than code, a key or a log line?"""
    s = collapse(s)
    if not 3 <= len(s) <= 60 or not re.search(r"[A-Za-z]{2}", s):
        return False
    if re.search(r"[{}<>=;$\\|^~`@#]|https?:|://|%[sdif]|\$\{|\.\w{2,4}$|^\W", s):
        return False
    if re.fullmatch(r"[A-Z0-9_]+", s) and "_" in s:
        return False
    if " " not in s and re.fullmatch(r"[a-z0-9_.\-]+", s):
        return False
    return len(s.split()) <= 8


def ui_facts(text: str, lang: str, ui: Set[str], screens: Set[str]) -> None:
    found: List[str] = []
    for m in UI_PROP_RE.finditer(text):
        found.append(m.group(1) or m.group(2) or m.group(3))
    for m in UI_CALL_RE.finditer(text):
        found.append(m.group(1))
    if lang in UI_JSX_LANGS:
        for m in UI_JSX_RE.finditer(text):
            found.append(m.group(1))
    seen: Set[str] = set()
    for s in found:
        s = collapse(s)
        if s in seen or not ui_ok(s):
            continue
        seen.add(s)
        ui.add(s)
        if len(seen) >= 50:
            break
    for rx in (SCREEN_RE, NAV_RE):
        for m in rx.finditer(text):
            if len(screens) < 30:
                screens.add(collapse(m.group(1)))



def norm_route(u: str) -> str:
    u = re.sub(r"^[a-zA-Z][a-zA-Z0-9+.-]*://[^/]*", "", u)
    u = re.split(r"[?#]|\$\{|<|:|\{", u, maxsplit=1)[0]
    u = u.rstrip("/")
    return u if len(u) >= 4 and u.startswith("/") and any(len(p) >= 3 for p in u.split("/")) else ""


def is_distinctive(lit: str) -> bool:
    if not IDENT_LIT_RE.match(lit):
        return False
    return "_" in lit or any(c.isupper() for c in lit[1:])


def text_facts(text: str, lang: str = "") -> TextFacts:
    tf = TextFacts()
    for m in STR_RE.finditer(text):
        lit = m.group(1) if m.group(1) is not None else m.group(2)
        if lit is None:
            continue
        fm = FMT_LIT_RE.match(lit)
        if fm and fm.group(1).lower() in FMT_EXTS:
            tf.fmts.add("." + fm.group(1).lower())
            continue
        if is_distinctive(lit):
            tf.lits.add(lit)
        elif FILE_LIT_RE.match(lit):
            tf.refs.add(lit.replace("\\", "/"))
    for m in PROC_RE.finditer(text):
        chunk = text[m.end(): m.end() + 300]
        for s in STR_RE.finditer(chunk):
            lit = s.group(1) if s.group(1) is not None else s.group(2)
            if lit:
                tf.proc.add(lit.replace("\\", "/"))
                for tok in re.split(r"\s+", lit.strip()):
                    if tok and tok != lit:
                        tf.proc.add(tok.replace("\\", "/"))
    for m in ROUTE_DEF_RE.finditer(text):
        r = norm_route(m.group(1))
        if r:
            tf.routes_def.add(r)
    for m in ROUTE_USE_RE.finditer(text):
        r = norm_route(m.group(1))
        if r:
            tf.routes_use.add(r)
    m = FFI_RE.search(text)
    if m:
        tf.ffi = True
        tf.ffi_ev = m.group(1)
    for m in NATIVE_DEF_RE.finditer(text):
        tf.native_defs.add(m.group(1))
    for m in PYINIT_RE.finditer(text):
        tf.native_defs.add(m.group(1))
    for m in EXPORT_DEF_RE.finditer(text):
        tf.exports.add(m.group(1))
    for m in BRIDGE_RE.finditer(text):
        tf.lits.add(m.group(1))
    cli_facts(text, tf.cli)
    ui_facts(text, lang, tf.ui, tf.screens)
    return tf


def native_key(name: str) -> str:
    """Normalise 'libocr_engine.so' / 'ocr_engine.dll' / 'ocr_engine' to 'ocr_engine'."""
    n = name.replace("\\", "/").rsplit("/", 1)[-1].lower()
    n = NATIVE_NAME_RE.sub("", n)
    n = re.sub(r"\.cpython-[\w\-]+$", "", n)
    n = re.sub(r"\.(?:abi3|pypy\d+-\w+|cp\d+-\w+)$", "", n)
    if n.startswith("lib") and len(n) > 4:
        n = n[3:]
    return n


# =============================================================================
# side-effect classification (heuristic tags on callee names, any language)
# =============================================================================

_EFFECT_SPECS = [
    ("proc", r"subprocess\.\w+|os\.(?:system|popen|spawn\w*|exec\w*|startfile)|popen|multiprocessing\.\w+|child_process\.\w+|"
             r"exec|execsync|execfile|execfilesync|spawn|spawnsync|fork|system|exec\.command|command::new|std::process::command|"
             r"processbuilder|createprocess\w*|shellexecute\w*|process\.start|runtime\.getruntime\(\)\.exec"),
    ("net", r"requests\.\w+|urllib\.[\w.]+|urlopen|httpx\.\w+|aiohttp\.\w+|socket\.\w+|http\.client\.\w+|https?\.(?:get|post|request|createserver)|"
            r"fetch|axios(?:\.\w+)?|xmlhttprequest|websocket|okhttp\w*|httpclient\.?\w*|urlsession\.\w+|curl_\w+|"
            r"(?:\w+\.)?(?:sendall|recvfrom|sendto)|net\.(?:dial|listen)|grpc\.\w+|smtplib\.\w+|ftplib\.\w+"),
    ("db", r"sqlite3\.\w+|psycopg2?\.\w+|pymysql\.\w+|sqlalchemy\.[\w.]+|pymongo\.\w+|redis\.\w+|"
           r"\w+\.(?:execute|executemany|executescript|fetchone|fetchall|fetchmany|rollback)|sql\.open|\w+\.(?:rawquery|execsql)"),
    ("fs", r"open|fopen|freopen|fread|fwrite|fclose|fgets|fputs|opendir|readdir|ifstream|ofstream|fstream|readfile|writefile|"
           r"createfile|deletefile|os\.(?:remove|unlink|rename|replace|makedirs|mkdir|rmdir|listdir|scandir|walk|chmod|chdir|symlink)|"
           r"shutil\.\w+|tempfile\.\w+|glob\.\w+|pathlib\.\w+|io\.open|codecs\.open|fs\.\w+|fs/promises\.\w+|files\.\w+|ioutil\.\w+|"
           r"os\.(?:open|openfile|readfile|writefile)|(?:[\w.]+\.)?(?:read_text|write_text|read_bytes|write_bytes|iterdir|rglob|unlink|"
           r"readfilesync|writefilesync|appendfilesync|createreadstream|createwritestream|readalltext|readallbytes|readalllines|"
           r"writealltext|writeallbytes|copyfile|rmtree|mkdirs)|json\.(?:dump|load)|pickle\.(?:dump|load)|"
           r"filereader|filewriter|fileinputstream|fileoutputstream|bufferedreader|bufferedwriter"),
    ("env", r"os\.(?:getenv|putenv|environ(?:\.\w+)?)|getenv|setenv|process\.env(?:\.\w+)?|system\.getenv|"
            r"environment\.getenvironmentvariable|sys\.argv|os\.args|std::env::\w+"),
    ("io", r"print|println|input|puts|printf|fprintf|scanf|cout|cerr|console\.\w+|logging\.\w+|logger\.\w+|log\.\w+|"
           r"sys\.std(?:out|err|in)(?:\.\w+)?|system\.out\.\w+|system\.err\.\w+|fmt\.(?:print|fprint|sprint)\w*|println!|eprintln!|dbg!|"
           r"print!|eprint!|std::cout|std::cerr|android\.util\.log\.\w+"),
    ("time", r"time\.(?:sleep|time|perf_counter|monotonic)|sleep|usleep|settimeout|setinterval|datetime\.(?:now|utcnow|today)|"
             r"date\.now|thread\.sleep|time\.now|instant::now"),
    ("rand", r"random\.\w+|secrets\.\w+|uuid\.\w+|math\.random|rand|srand|crypto\.random\w*|randomuuid"),
    ("thread", r"threading\.\w+|thread\.\w+|asyncio\.(?:create_task|gather|run|ensure_future|run_in_executor)|"
               r"concurrent\.futures\.\w+|threadpoolexecutor|processpoolexecutor|std::thread|pthread_create|promise\.all|executors\.\w+"),
    ("ffi", r"ctypes\.\w+|cdll\.?\w*|windll\.?\w*|cffi\.\w+|dlopen|loadlibrary|system\.loadlibrary|system\.load"),
    ("dyn", r"eval|__import__|importlib\.\w+|pickle\.loads?|marshal\.loads?|class\.forname|vm\.\w+|reflect\.\w+"),
]
EFFECT_RX = [(tag, re.compile(r"^(?:%s)$" % pat, re.I)) for tag, pat in _EFFECT_SPECS]


def classify_effects(names: Iterable[str], lang: str) -> List[str]:
    tags: Set[str] = set()
    for n in names:
        if not n:
            continue
        if lang == "python" and n in ("exec", "eval", "compile", "__import__"):
            tags.add("dyn")
            continue
        for tag, rx in EFFECT_RX:
            if rx.match(n):
                tags.add(tag)
    return sorted(tags)


# =============================================================================
# Python extractor (built-in ast, no dependencies)
# =============================================================================

def py_dotted(n: ast.AST) -> str:
    parts: List[str] = []
    while True:
        if isinstance(n, ast.Attribute):
            parts.append(n.attr)
            n = n.value
        elif isinstance(n, ast.Name):
            parts.append(n.id)
            break
        elif isinstance(n, ast.Call):
            parts.append(py_dotted(n.func) + "()")
            break
        elif isinstance(n, ast.Subscript):
            parts.append(py_dotted(n.value) + "[]")
            break
        else:
            parts.append("?")
            break
    return ".".join(reversed(parts))


def py_args_str(args: ast.arguments) -> str:
    a = copy.deepcopy(args)

    def shrink(d):
        if d is None:
            return None
        try:
            s = ast.unparse(d)
        except Exception:
            return d
        return d if len(s) <= 30 and "\n" not in s else ast.Constant(value=Ellipsis)

    a.defaults = [shrink(d) for d in a.defaults]
    a.kw_defaults = [shrink(d) for d in a.kw_defaults]
    return collapse(ast.unparse(a))


def py_deco(d: ast.AST) -> str:
    s = collapse(ast.unparse(d))
    if len(s) <= 80:
        return s
    if isinstance(d, ast.Call):
        return collapse(ast.unparse(d.func)) + "(...)"
    return "..."


def py_tparams(node: ast.AST) -> str:
    """PEP 695 type parameters, e.g. '[T, *Ts]' (empty on Python < 3.12 or when absent)."""
    tps = getattr(node, "type_params", None) or []
    try:
        return "[" + ", ".join(collapse(ast.unparse(p)) for p in tps) + "]" if tps else ""
    except Exception:
        return ""


def py_short_value(n: Optional[ast.AST]) -> str:
    if n is None:
        return ""
    try:
        s = collapse(ast.unparse(n))
    except Exception:
        return "..."
    return s if len(s) <= 48 else "..."


def is_main_guard(test: ast.AST) -> bool:
    if isinstance(test, ast.Compare) and isinstance(test.left, ast.Name) and test.left.id == "__name__":
        return any(isinstance(c, ast.Constant) and c.value == "__main__" for c in test.comparators)
    return False


def is_type_checking(test: ast.AST) -> bool:
    return (isinstance(test, ast.Name) and test.id == "TYPE_CHECKING") or \
           (isinstance(test, ast.Attribute) and test.attr == "TYPE_CHECKING")


def _targets(t: ast.AST) -> Iterable[ast.AST]:
    if isinstance(t, (ast.Tuple, ast.List)):
        for e in t.elts:
            yield from _targets(e)
    elif isinstance(t, ast.Starred):
        yield from _targets(t.value)
    else:
        yield t


class PyExtractor:
    def __init__(self, text: str, rel: str):
        self.text = text
        self.mod = Module(path=rel, lang="python", mode="ast", lines=text.count("\n") + 1)
        self.src_lines = text.split("\n")

    def run(self) -> Module:
        tree = ast.parse(self.text)
        self.mod.doc = summarize(ast.get_docstring(tree) or "")
        self.block(tree.body, self.mod.syms, "module", None, False)
        return self.mod

    # -- statements ---------------------------------------------------------
    def block(self, stmts, out: List[Sym], scope: str, cls: Optional[str], typing: bool):
        for s in stmts:
            t = type(s)
            if t in (ast.FunctionDef, ast.AsyncFunctionDef):
                out.append(self.func(s, cls))
            elif t is ast.ClassDef:
                out.append(self.klass(s))
            elif t.__name__ == "TypeAlias":          # Python 3.12+: type Name[T] = value
                v = py_short_value(s.value)
                nm = s.name.id if isinstance(s.name, ast.Name) else collapse(ast.unparse(s.name))
                out.append(Sym("type", nm, f"type {nm}{py_tparams(s)} = {v or '...'}", s.lineno,
                               getattr(s, "end_lineno", s.lineno), has_body=False, value=v))
            elif t is ast.Import:
                self.mod.imports.append(Imp(spec=s.names[0].name, line=s.lineno, kind="import", typing_only=typing,
                                            text=collapse(ast.unparse(s)),
                                            names=[a.name + (f" as {a.asname}" if a.asname else "") for a in s.names]))
            elif t is ast.ImportFrom:
                self.mod.imports.append(Imp(spec=s.module or "", level=s.level, line=s.lineno, kind="from",
                                            typing_only=typing, text=collapse(ast.unparse(s)),
                                            names=[a.name + (f" as {a.asname}" if a.asname else "") for a in s.names],
                                            star=any(a.name == "*" for a in s.names)))
            elif t in (ast.Assign, ast.AnnAssign, ast.AugAssign):
                self.assign(s, out, scope)
            elif t is ast.Expr:
                if scope == "module" and isinstance(s.value, ast.Call):
                    self.mod.top_calls.append(py_dotted(s.value.func))
                    if len(self.mod.stmts) < 40:
                        self.mod.stmts.append((s.lineno, clip(self.src_lines[s.lineno - 1].strip(), 100)))
            elif t is ast.If:
                if is_main_guard(s.test):
                    names = []
                    for n in ast.walk(ast.Module(body=s.body, type_ignores=[])):
                        if isinstance(n, ast.Call):
                            names.append(py_dotted(n.func))
                    self.mod.entry = ["__main__: " + more(uniq_sorted(names), 6)] if names else ["__main__"]
                else:
                    self.block(s.body, out, scope, cls, typing or is_type_checking(s.test))
                    self.block(s.orelse, out, scope, cls, typing)
            elif t is ast.Try or t.__name__ == "TryStar":
                self.block(s.body, out, scope, cls, typing)
                for h in s.handlers:
                    self.block(h.body, out, scope, cls, typing)
                self.block(s.orelse, out, scope, cls, typing)
                self.block(s.finalbody, out, scope, cls, typing)
            elif t in (ast.With, ast.AsyncWith):
                self.block(s.body, out, scope, cls, typing)
            elif t in (ast.For, ast.AsyncFor, ast.While):
                self.block(s.body, out, scope, cls, typing)
                self.block(s.orelse, out, scope, cls, typing)
            elif t.__name__ == "Match":
                for c in s.cases:
                    self.block(c.body, out, scope, cls, typing)

    def assign(self, s, out: List[Sym], scope: str):
        line, end = s.lineno, getattr(s, "end_lineno", s.lineno)
        if isinstance(s, ast.AnnAssign):
            if isinstance(s.target, ast.Name):
                v = py_short_value(s.value)
                ann = collapse(ast.unparse(s.annotation))
                sig = f"{s.target.id}: {ann}" + (f" = {v}" if s.value is not None else "")
                out.append(Sym("const" if s.target.id.isupper() else "var", s.target.id, sig, line, end, value=v))
            return
        if isinstance(s, ast.AugAssign):
            if isinstance(s.target, ast.Name) and s.target.id == "__all__":
                self._all(s.value)
            return
        v = py_short_value(s.value)
        for tg in s.targets:
            for t in _targets(tg):
                if isinstance(t, ast.Name):
                    if t.id == "__all__":
                        self._all(s.value)
                    val = v if isinstance(tg, ast.Name) else "..."
                    out.append(Sym("const" if t.id.isupper() else "var", t.id, f"{t.id} = {val}", line, end, value=val))

    def _all(self, v: ast.AST):
        if isinstance(v, (ast.List, ast.Tuple)):
            self.mod.exports_all += [e.value for e in v.elts if isinstance(e, ast.Constant) and isinstance(e.value, str)]

    # -- definitions --------------------------------------------------------
    def func(self, s, cls: Optional[str]) -> Sym:
        is_async = isinstance(s, ast.AsyncFunctionDef)
        start = min([s.lineno] + [d.lineno for d in s.decorator_list])
        ret = f" -> {collapse(ast.unparse(s.returns))}" if s.returns is not None else ""
        sig = f"{'async def' if is_async else 'def'} {s.name}{py_tparams(s)}({py_args_str(s.args)}){ret}"
        sym = Sym("method" if cls else "func", s.name, sig, start, s.end_lineno,
                  doc=summarize(ast.get_docstring(s) or ""), decos=[py_deco(d) for d in s.decorator_list])
        calls, raises, writes, notes, refs = self.facts(s)
        sym.calls = sorted(calls)
        sym.raises = sorted(raises)
        sym.writes = [k for k, _ in sorted(writes.items(), key=lambda kv: (kv[1], kv[0]))]
        sym.notes = notes + (["async"] if is_async else [])
        sym.effects = classify_effects(list(calls) + sorted(refs), "python")
        return sym

    def klass(self, s: ast.ClassDef) -> Sym:
        start = min([s.lineno] + [d.lineno for d in s.decorator_list])
        bases = []
        for b in s.bases:
            t = collapse(ast.unparse(b))
            bases.append(t if len(t) <= 40 else "...")
        for k in s.keywords:
            t = collapse(ast.unparse(k.value))
            bases.append((f"{k.arg}=" if k.arg else "**") + (t if len(t) <= 40 else "..."))
        sig = f"class {s.name}{py_tparams(s)}" + (f"({', '.join(bases)})" if bases else "")
        sym = Sym("class", s.name, sig, start, s.end_lineno, doc=summarize(ast.get_docstring(s) or ""),
                  decos=[py_deco(d) for d in s.decorator_list])
        self.block(s.body, sym.children, "class", s.name, False)
        attrs: List[str] = []
        for ch in sym.children:
            if ch.kind == "method" and ch.name == "__init__":
                attrs = list(ch.writes)
        extra = sorted({w for ch in sym.children if ch.kind == "method" for w in ch.writes} - set(attrs))
        if attrs:
            sym.notes.append("attrs: " + more(attrs))
        if extra:
            sym.notes.append("set-elsewhere: " + more(extra))
        return sym

    def facts(self, fn):
        calls: Set[str] = set()
        refs: Set[str] = set()
        raises: Set[str] = set()
        writes: Dict[str, int] = {}
        globs: Set[str] = set()
        assigned: Set[str] = set()
        inner: List[str] = []
        notes: List[str] = []
        dyn = False
        gen = False
        stack: List[Tuple[ast.AST, int]] = [(c, 0) for c in reversed(fn.body)]
        while stack:
            n, depth = stack.pop()
            t = type(n)
            d2 = depth
            if t is ast.Call:
                name = py_dotted(n.func)
                calls.add(name)
                if name in ("getattr", "setattr", "delattr") and len(n.args) >= 2 and not isinstance(n.args[1], ast.Constant):
                    dyn = True
            elif t is ast.Raise:
                if n.exc is None:
                    raises.add("re-raise")
                else:
                    e = n.exc.func if isinstance(n.exc, ast.Call) else n.exc
                    raises.add(py_dotted(e))
            elif t in (ast.Yield, ast.YieldFrom):
                if depth == 0:
                    gen = True
            elif t is ast.Global:
                globs.update(n.names)
            elif t in (ast.Assign, ast.AugAssign, ast.AnnAssign):
                tgs = n.targets if t is ast.Assign else [n.target]
                for tg in tgs:
                    for x in _targets(tg):
                        if isinstance(x, ast.Attribute) and isinstance(x.value, ast.Name) and x.value.id in ("self", "cls"):
                            writes[x.attr] = min(writes.get(x.attr, 10 ** 9), getattr(x, "lineno", 0))
                        elif isinstance(x, ast.Name):
                            assigned.add(x.id)
            elif t is ast.Attribute:
                d = py_dotted(n)
                if d in ("os.environ", "sys.argv", "sys.stdout", "sys.stderr", "sys.stdin"):
                    refs.add(d)
            elif t in (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef):
                inner.append(n.name)
                d2 = depth + 1
            elif t is ast.Lambda:
                d2 = depth + 1
            for ch in ast.iter_child_nodes(n):
                stack.append((ch, d2))
        if dyn:
            refs.add("__import__")
        gw = sorted(globs & assigned)
        if gen:
            notes.append("generator")
        if gw:
            notes.append("global-write: " + ", ".join(gw))
        if inner:
            notes.append("inner: " + more(sorted(set(inner)), 6))
        return calls, raises, writes, notes, refs


# =============================================================================
# regex fallback (unknown languages, or tree-sitter unavailable): approximate but never silent
# =============================================================================

_MOD = r"(?:(?:public|private|protected|internal|static|abstract|final|open|override|async|export|default|partial|sealed|data|" \
       r"suspend|inline|virtual|extern|unsafe|const|pub(?:\([^)]*\))?)\s+)*"
RX_CLASS = re.compile(r"^\s*" + _MOD + r"(class|struct|interface|trait|enum|object|module|protocol|namespace|impl|record)\s+([A-Za-z_][\w.:<>]*)(.*)$")
RX_FUNC = re.compile(r"^\s*" + _MOD + r"(?:function|func|fun|fn|def|sub|proc|procedure)\s*\*?\s+([A-Za-z_][\w.:<>!?]*)\s*(\(.*)?$")
RX_FUNC_BARE = re.compile(r"^\s*(?:function\s+)?([A-Za-z_][\w]*)\s*\(\)\s*\{")
RX_CFUNC = re.compile(r"^\s*(?:[A-Za-z_][\w:<>,\s\*&\[\]]*?[\s\*&])([A-Za-z_~][\w:~]*)\s*\(([^;{}]*)\)\s*(?:const\s*)?(?:noexcept\s*)?\{?\s*$")
KEYWORDS_NOT_FUNCS = {"if", "for", "while", "switch", "catch", "return", "else", "do", "sizeof", "foreach", "using", "lock", "fixed", "when"}
RX_IMPORTS = [
    (re.compile(r"^\s*#\s*include\s*([<\"])([^>\"]+)[>\"]"), "include"),
    (re.compile(r"^\s*(?:require_relative)\s*\(?\s*['\"]([^'\"]+)['\"]"), "require_relative"),
    (re.compile(r"^\s*(?:require|load)\s*\(?\s*['\"]([^'\"]+)['\"]"), "require"),
    (re.compile(r"^\s*from\s+([\w./]+)\s+import"), "from"),
    (re.compile(r"^\s*import\s+(?:static\s+)?['\"]?([\w.*/@:-]+)"), "import"),
    (re.compile(r"^\s*using\s+(?:static\s+)?([\w.]+)\s*;"), "using"),
    (re.compile(r"^\s*use\s+([\w:\\]+)"), "use"),
    (re.compile(r"^\s*(?:source|\.)\s+([^\s;]+)"), "source"),
]
RX_STRIP_STR = re.compile(r'"(?:[^"\\\n]|\\.)*"|\'(?:[^\'\\\n]|\\.)*\'')
END_LANGS = {"python", "ruby", "lua", "elixir", "julia", "bash", "batch", "powershell", "perl", "r", "sql", "haskell"}


def opens_body(code: str) -> bool:
    """True if a function header line has a body brace, ignoring '{}' in parameters and C++ initializer lists."""
    prev = None
    while prev != code:
        prev, code = code, re.sub(r"\([^()]*\)", "", code)
    code = re.sub(r"((?<!:):(?!:)\s*\w+|,\s*\w+)\s*\{[^{}]*\}", r"\1", code)
    return "{" in code


def _indent_ends(syms: List[Sym], lines: List[str]) -> None:
    """Approximate end lines by indentation, including a closing 'end' / '}' at the header's own level."""
    for s in syms:
        head = lines[s.line - 1]
        ind = len(head) - len(head.lstrip())
        for j in range(s.line, len(lines)):
            t = lines[j].strip()
            if not t:
                continue
            if len(lines[j]) - len(lines[j].lstrip()) > ind or t == "{":
                s.end = j + 1
                continue
            if re.match(r"(?:end\b|\})", t):
                s.end = j + 1
            break
        _indent_ends(s.children, lines)


def regex_extract(text: str, rel: str, lang: str, note: str = "") -> Module:
    mod = Module(path=rel, lang=lang, mode="regex", lines=text.count("\n") + 1)
    if note:
        mod.notes.append(note)
    lines = text.split("\n")
    brace = lang not in END_LANGS
    stack: List[Tuple[Sym, int]] = []     # open containers (sym, depth at open)
    depth = 0
    skip_until: Optional[int] = None      # inside a function body: ignore nested declarations
    pending: Optional[Sym] = None
    cur_func: Optional[Tuple[Sym, int]] = None
    for i, raw in enumerate(lines, 1):
        code = RX_STRIP_STR.sub('""', raw)
        code = re.sub(r"(//|#|--).*$", "", code) if lang not in ("c", "cpp") or "#include" not in code else code
        stripped = code.strip()
        if not stripped:
            continue
        opens = code.count("{") if brace else 0
        closes = code.count("}") if brace else 0
        in_body = skip_until is not None
        if not in_body and not stripped.startswith(("*", "/*", "//")):
            matched = False
            for rx, kind in RX_IMPORTS:
                m = rx.match(raw)
                if m:
                    spec = m.group(2) if kind == "include" else m.group(1)
                    mod.imports.append(Imp(spec=spec, kind="include-sys" if (kind == "include" and m.group(1) == "<") else kind,
                                           line=i, text=clip(raw.strip(), 160)))
                    matched = True
                    break
            if not matched:
                m = RX_CLASS.match(code)
                if m and not code.rstrip().endswith(";") or (m and "{" in code):
                    sym = Sym("class", m.group(2), clip(code.strip().rstrip("{").strip(), 200), i, i)
                    (stack[-1][0].children if stack else mod.syms).append(sym)
                    if brace:
                        if "{" in code:
                            stack.append((sym, depth))
                        else:
                            pending = sym
                    else:
                        stack.append((sym, depth))
                else:
                    m = RX_FUNC.match(code) or (RX_FUNC_BARE.match(code) if lang == "bash" else None)
                    m2 = None
                    if not m and brace and lang not in ("python",):
                        m2 = RX_CFUNC.match(re.sub(r"\{[^{}]*\}(?=[^{}]*\))", "0", code))     # '= {}' defaults
                        if m2 and m2.group(1) in KEYWORDS_NOT_FUNCS:
                            m2 = None
                    mm = m or m2
                    if mm:
                        name = mm.group(1)
                        sym = Sym("method" if stack else "func", name, clip(code.strip().rstrip("{").strip(), 240), i, i)
                        (stack[-1][0].children if stack else mod.syms).append(sym)
                        if brace and opens_body(code):
                            skip_until = depth
                            cur_func = (sym, depth)
                        elif brace:
                            pending = sym
                        else:
                            cur_func = (sym, depth)
            if brace and pending is not None and "{" in code and not matched:
                pass
        elif brace and pending is None:
            pass
        if brace:
            if pending is not None and "{" in code and pending.line != i and not RX_CLASS.match(code) and not RX_FUNC.match(code):
                if pending.kind == "class":
                    stack.append((pending, depth))
                else:
                    skip_until = depth
                    cur_func = (pending, depth)
                pending = None
            depth += opens - closes
            while stack and depth <= stack[-1][1] and closes:
                stack[-1][0].end = i
                stack.pop()
            if skip_until is not None and depth <= skip_until and closes:
                if cur_func:
                    cur_func[0].end = i
                skip_until = None
                cur_func = None
    if lang in ("python", "ruby", "lua", "bash", "elixir", "julia"):
        _indent_ends(mod.syms, lines)
    for sym in mod.syms:
        if sym.end < sym.line:
            sym.end = sym.line
    mod.notes.append("approximate regex parse")
    return mod


# =============================================================================
# tree-sitter extractor (one table-driven engine for many languages)
# =============================================================================

_TS_LOCAL = threading.local()      # one parser per language PER THREAD: Parser objects are not thread-safe


def get_ts_parser(lang: str):
    """Return a tree-sitter Parser for `lang` (cached per thread), or None when no grammar is installed."""
    cache = getattr(_TS_LOCAL, "cache", None)
    if cache is None:
        cache = _TS_LOCAL.cache = {}
    if lang in cache:
        return cache[lang]
    parser = None
    try:
        from tree_sitter import Language, Parser  # type: ignore
        spec = TS_PACKAGES.get(lang)
        language = None
        if spec:
            try:
                mod = importlib.import_module(spec[0])
                language = Language(getattr(mod, spec[1])())
            except Exception:
                language = None
        if language is not None:
            try:
                parser = Parser(language)
            except TypeError:
                parser = Parser()
                parser.set_language(language)
    except Exception:
        parser = None
    if parser is None:
        names = [lang] + {"c_sharp": ["csharp"], "objc": ["objective_c", "objectivec"], "vb": ["vb_net"]}.get(lang, [])
        for modname in ("tree_sitter_language_pack", "tree_sitter_languages"):
            try:
                pack = importlib.import_module(modname)
            except Exception:
                continue
            for nm in names:
                try:
                    if hasattr(pack, "get_parser"):                   # pack v1 / tree_sitter_languages
                        parser = pack.get_parser(nm)
                    else:                                              # pack v2: get_language()
                        from tree_sitter import Parser  # type: ignore
                        language = pack.get_language(nm)
                        try:
                            parser = Parser(language)
                        except TypeError:
                            parser = Parser()
                            parser.set_language(language)
                    break
                except Exception:
                    parser = None
            if parser is not None:
                break
    cache[lang] = parser
    return parser


KIND_MAP = {
    "class_declaration": "class", "abstract_class_declaration": "class", "class_specifier": "class",
    "record_declaration": "class", "struct_specifier": "struct", "struct_item": "struct",
    "struct_declaration": "struct", "record_struct_declaration": "struct", "union_specifier": "struct",
    "union_item": "struct", "interface_declaration": "interface", "trait_item": "trait",
    "protocol_declaration": "interface", "enum_declaration": "enum", "enum_specifier": "enum",
    "enum_item": "enum", "namespace_definition": "namespace", "namespace_declaration": "namespace",
    "file_scoped_namespace_declaration": "namespace", "mod_item": "namespace", "internal_module": "namespace",
    "module": "namespace", "impl_item": "impl", "object_declaration": "object", "companion_object": "object",
    "annotation_type_declaration": "interface",
}
CONTAINER_KINDS = {"class", "struct", "interface", "enum", "trait", "impl", "object", "namespace"}
NAME_TYPES = {"identifier", "type_identifier", "simple_identifier", "field_identifier", "property_identifier",
              "constant", "name", "namespace_identifier", "package_identifier"}


class TSCfg:
    def __init__(self, classes, funcs, imports, calls, throws, vars_, wrappers, bodies=(), package=()):
        self.classes, self.funcs, self.imports = set(classes), set(funcs), set(imports)
        self.calls, self.throws, self.vars = set(calls), set(throws), set(vars_)
        self.wrappers, self.bodies, self.package = set(wrappers), set(bodies), set(package)
        self.rx: Dict[str, "re.Pattern"] = {}

    def is_class(self, t): return t in self.classes or ("class" in self.rx and bool(self.rx["class"].match(t)))
    def is_func(self, t): return t in self.funcs or ("func" in self.rx and bool(self.rx["func"].match(t)))
    def is_import(self, t): return t in self.imports or ("import" in self.rx and bool(self.rx["import"].match(t)))
    def is_call(self, t): return t in self.calls or ("call" in self.rx and bool(self.rx["call"].match(t)))
    def is_throw(self, t): return t in self.throws or ("throw" in self.rx and bool(self.rx["throw"].match(t)))


_JS = dict(
    classes={"class_declaration", "abstract_class_declaration", "interface_declaration", "enum_declaration",
             "internal_module", "module"},
    funcs={"function_declaration", "generator_function_declaration", "method_definition", "method_signature",
           "function_signature", "abstract_method_signature"},
    imports={"import_statement"}, calls={"call_expression", "new_expression"}, throws={"throw_statement"},
    vars_={"lexical_declaration", "variable_declaration", "public_field_definition", "field_definition",
           "property_signature", "type_alias_declaration"},
    wrappers={"export_statement", "ambient_declaration", "program", "statement_block"},
    bodies={"class_body", "interface_body", "enum_body", "statement_block", "object_type"})
TS_CFGS: Dict[str, TSCfg] = {
    "javascript": TSCfg(**_JS), "typescript": TSCfg(**_JS), "tsx": TSCfg(**_JS),
    "c": TSCfg(classes={"struct_specifier", "union_specifier", "enum_specifier"}, funcs={"function_definition"},
               imports={"preproc_include"}, calls={"call_expression"}, throws=set(),
               vars_={"declaration", "type_definition", "preproc_def", "preproc_function_def"},
               wrappers={"translation_unit", "linkage_specification", "declaration_list", "field_declaration_list",
                         "preproc_ifdef", "preproc_if", "preproc_else", "preproc_elif", "preproc_ifndef"},
               bodies={"field_declaration_list", "enumerator_list", "compound_statement"}),
    "cpp": TSCfg(classes={"class_specifier", "struct_specifier", "union_specifier", "enum_specifier",
                          "namespace_definition"},
                 funcs={"function_definition"}, imports={"preproc_include"}, calls={"call_expression"},
                 throws={"throw_statement"},
                 vars_={"declaration", "field_declaration", "type_definition", "preproc_def", "preproc_function_def",
                        "alias_declaration"},
                 wrappers={"translation_unit", "linkage_specification", "declaration_list", "field_declaration_list",
                           "template_declaration", "preproc_ifdef", "preproc_if", "preproc_else", "preproc_elif",
                           "preproc_ifndef", "access_specifier"},
                 bodies={"field_declaration_list", "declaration_list", "enumerator_list", "compound_statement"}),
    "java": TSCfg(classes={"class_declaration", "interface_declaration", "enum_declaration", "record_declaration",
                           "annotation_type_declaration"},
                  funcs={"method_declaration", "constructor_declaration"}, imports={"import_declaration"},
                  calls={"method_invocation", "object_creation_expression"}, throws={"throw_statement"},
                  vars_={"field_declaration", "constant_declaration"},
                  wrappers={"program", "class_body", "interface_body", "enum_body", "enum_body_declarations"},
                  bodies={"class_body", "interface_body", "enum_body"}, package={"package_declaration"}),
    "kotlin": TSCfg(classes={"class_declaration", "object_declaration", "interface_declaration", "companion_object"},
                    funcs={"function_declaration", "secondary_constructor"}, imports={"import", "import_header"},
                    calls={"call_expression"}, throws={"jump_expression"}, vars_={"property_declaration"},
                    wrappers={"source_file", "class_body", "enum_class_body", "ERROR"},
                    bodies={"class_body", "enum_class_body", "function_body"}, package={"package_header"}),
    "go": TSCfg(classes={"type_spec"}, funcs={"function_declaration", "method_declaration"},
                imports={"import_spec"}, calls={"call_expression"}, throws=set(),
                vars_={"const_spec", "var_spec"},
                wrappers={"source_file", "type_declaration", "const_declaration", "var_declaration",
                          "import_declaration", "import_spec_list"},
                bodies={"block"}, package={"package_clause"}),
    "rust": TSCfg(classes={"struct_item", "enum_item", "trait_item", "impl_item", "mod_item", "union_item"},
                  funcs={"function_item", "function_signature_item"}, imports={"use_declaration"},
                  calls={"call_expression", "macro_invocation"}, throws=set(),
                  vars_={"const_item", "static_item", "type_item", "macro_definition", "field_declaration"},
                  wrappers={"source_file", "declaration_list"}, bodies={"declaration_list", "field_declaration_list",
                                                                        "enum_variant_list", "block"}),
    "c_sharp": TSCfg(classes={"class_declaration", "struct_declaration", "interface_declaration", "enum_declaration",
                              "record_declaration", "record_struct_declaration", "namespace_declaration",
                              "file_scoped_namespace_declaration"},
                     funcs={"method_declaration", "constructor_declaration", "destructor_declaration",
                            "operator_declaration"},
                     imports={"using_directive"}, calls={"invocation_expression", "object_creation_expression"},
                     throws={"throw_statement", "throw_expression"},
                     vars_={"property_declaration", "field_declaration", "event_field_declaration"},
                     wrappers={"compilation_unit", "declaration_list", "global_statement"},
                     bodies={"declaration_list", "enum_member_declaration_list", "block"}),
}


def generic_cfg() -> TSCfg:
    cfg = TSCfg(classes=set(), funcs=set(), imports=set(), calls=set(), throws=set(), vars_=set(),
                wrappers={"program", "source_file", "module", "compilation_unit", "translation_unit", "chunk",
                          "body_statement", "declaration_list", "class_body", "block", "ERROR"},
                bodies={"block", "body_statement", "class_body", "declaration_list", "compound_statement"})
    cfg.rx = {
        "class": re.compile(r"^(?:class|struct|interface|trait|enum|object|protocol|record|impl|module|namespace)(?:_declaration|_definition|_specifier|_item|_statement)?$"),
        "func": re.compile(r"^(?:function|method|procedure|subroutine|constructor|func|singleton_method|fun)(?:_declaration|_definition|_item|_statement|_signature)?$"),
        "import": re.compile(r"^(?:import|include|require|using|use)(?:_declaration|_statement|_directive|_header|_clause)?$"),
        "call": re.compile(r"^(?:call|invocation|method_call)(?:_expression)?$"),
        "throw": re.compile(r"^(?:throw|raise)(?:_statement|_expression)?$"),
    }
    return cfg


def get_cfg(lang: str) -> TSCfg:
    return TS_CFGS.get(lang) or generic_cfg()


def comment_first_line(txt: str) -> str:
    t = txt.strip()
    for tok in ("/**", "/*", "///", "//!", "//", "#", "--"):
        if t.startswith(tok):
            t = t[len(tok):]
            break
    if t.endswith("*/"):
        t = t[:-2]
    keep: List[str] = []
    for ln in t.splitlines():
        ln = re.sub(r"^\s*(?:\*|///?|//!|#|--)\s?", "", ln).strip()
        if ln.startswith("@"):
            if keep:
                break
            continue
        if not ln:
            if keep:
                break
            continue
        keep.append(ln)
    return summarize(" ".join(keep))


LICENSE_RX = re.compile(r"copyright|licen[sc]e|spdx|permission is hereby|all rights reserved", re.I)
JS_FUNC_VALUES = {"arrow_function", "function_expression", "function", "generator_function", "function_declaration"}


def first_assign(t: str) -> int:
    """Index of the first '=' that is an assignment (not inside brackets/generics, not ==, =>, <=, ...)."""
    depth = angle = 0
    for i, c in enumerate(t):
        prev = t[i - 1] if i else ""
        nxt = t[i + 1] if i + 1 < len(t) else ""
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "<" and (prev.isalnum() or prev in "_>") and nxt not in "=<":
            angle += 1
        elif c == ">" and angle > 0 and prev not in "=-":
            angle -= 1
        elif c == "=" and depth == 0 and angle == 0 and nxt not in "=>" and prev not in "=!<>+-*/%&|^:":
            return i
    return -1


def first_top(t: str, targets: Tuple[str, ...]) -> int:
    """First index of any target string at bracket/generic depth 0."""
    depth = angle = 0
    for i, c in enumerate(t):
        prev = t[i - 1] if i else ""
        nxt = t[i + 1] if i + 1 < len(t) else ""
        if depth == 0 and angle == 0 and any(t.startswith(x, i) for x in targets):
            return i
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "<" and (prev.isalnum() or prev in "_>") and nxt not in "=<":
            angle += 1
        elif c == ">" and angle > 0 and prev not in "=-":
            angle -= 1
    return -1


def balanced_cut(t: str, n: int) -> str:
    cut = t[:n]
    stack: List[str] = []
    for c in cut:
        if c in "([{":
            stack.append(c)
        elif c in ")]}" and stack:
            stack.pop()
    return cut + " /*...*/" + "".join({"(": ")", "[": "]", "{": "}"}[c] for c in reversed(stack))


def elide_value(text: str, maxlen: int, lang: str = "") -> str:
    """Shorten a declaration but keep it parseable: cut at the value / accessor body and leave a neutral placeholder."""
    t = collapse(text)
    if len(t) <= maxlen:
        return t
    semi = ";" if t.endswith(";") else ""
    pos = first_assign(t)
    if pos >= 0:
        head, val = t[:pos].rstrip(), t[pos + 1:].strip()
        ph = "{}" if val.startswith("{") else ("[]" if val.startswith("[") else ('""' if val[:1] in "\"'`" else "0"))
        return f"{head} = {ph} /*...*/{semi}"
    pos = first_top(t, (" by ",))
    if pos >= 0:
        return t[:pos].rstrip() + " /*...*/" + semi
    pos = first_top(t, ("=>",))
    if pos >= 0:
        head = t[:pos].rstrip()
        return head + (" { get; } /*...*/" if lang == "c_sharp" else " /*...*/" + semi)
    pos = first_top(t, ("{",))
    if pos >= 0:
        head = t[:pos].rstrip()
        if head.endswith(":"):
            return head + " any /*...*/" + semi
        return head + (" { get; set; } /*...*/" if lang == "c_sharp" else " /*...*/" + semi)
    return balanced_cut(t, maxlen) + semi


def shrink_params(t: str) -> str:
    """Drop default values / annotation arguments inside the first-level parentheses of a long header."""
    out: List[str] = []
    depth = 0
    skip = 0          # >0 while skipping a default value; counts nesting
    i = 0
    n = len(t)
    while i < n:
        c = t[i]
        if skip:
            if c in "([{":
                skip += 1
            elif c in ")]}":
                if skip == 1:
                    skip = 0
                    continue          # let the main branch handle the closing bracket
                skip -= 1
            elif c == "," and skip == 1:
                skip = 0
                continue
            i += 1
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "=" and depth == 1:
            prev = t[i - 1] if i else ""
            nxt = t[i + 1] if i + 1 < n else ""
            if nxt not in "=>" and prev not in "=!<>":
                while out and out[-1] == " ":
                    out.pop()
                skip = 1
                i += 1
                continue
        out.append(c)
        i += 1
    return "".join(out)


def fit_header(txt: str) -> str:
    txt = collapse(txt)
    if len(txt) > 400:
        txt = collapse(shrink_params(txt))
    if len(txt) > 1500:
        txt = re.sub(r"\((?:[^()]|\([^()]*\))*\)", "()", txt, count=1)
    return txt if len(txt) <= 1500 else txt[:1500]


class TSExtractor:
    def __init__(self, parser, lang: str, src: bytes, rel: str):
        self.parser, self.lang, self.b = parser, lang, src
        self.cfg = get_cfg(lang)
        self.mod = Module(path=rel, lang=lang, mode="ts", lines=src.count(b"\n") + 1)
        self.access = ""
        self.extern_c = False
        self.template_prefix = ""
        self.export_prefix = ""

    # -- helpers -----------------------------------------------------------
    def text(self, n) -> str:
        return self.b[n.start_byte:n.end_byte].decode("utf-8", "replace")

    def row(self, n) -> int:
        return n.start_point[0] + 1

    def erow(self, n) -> int:
        return n.end_point[0] + 1

    def field(self, n, name):
        try:
            return n.child_by_field_name(name)
        except Exception:
            return None

    def run(self) -> Module:
        tree = self.parser.parse(self.b)
        root = tree.root_node
        if getattr(root, "has_error", False):
            self.mod.partial = True
            self.mod.notes.append("grammar reported parse errors: structure may be incomplete")
        for ch in root.children:
            if "comment" in ch.type:
                t = self.text(ch)
                if not LICENSE_RX.search(t[:400]):
                    self.mod.doc = comment_first_line(t)
                    break
            elif ch.is_named:
                break
        self.visit(root, None, self.mod.syms, True)
        for q, s in walk_syms(self.mod.syms):
            if s.name in ("main", "Main") and s.kind in ("func", "method") and s.has_body:
                self.mod.entry.append(f"{q}()")
        self.mod.entry = self.mod.entry[:3]
        return self.mod

    def visit(self, node, parent: Optional[Sym], out: List[Sym], top: bool):
        pending = None
        for ch in node.children:
            if not ch.is_named:
                continue
            if "comment" in ch.type:
                pending = ch
                continue
            doc = ""
            if pending is not None and ch.start_point[0] - pending.end_point[0] <= 1:
                doc = comment_first_line(self.text(pending))
            pending = None
            self.handle(ch, parent, out, doc, top)

    def handle(self, n, parent, out, doc, top):
        t, cfg = n.type, self.cfg
        if t == "access_specifier":
            self.access = collapse(self.text(n)).rstrip(":").strip()
            return
        if t in cfg.package:
            self.mod.pkg = re.sub(r"^(?:package|namespace)\s+|;\s*$", "", collapse(self.text(n))).strip()
            return
        if cfg.is_import(t):
            self.add_import(n)
            return
        if t in ("preproc_if", "preproc_ifdef", "preproc_ifndef", "preproc_else", "preproc_elif", "preproc_elifdef"):
            self.visit(n, parent, out, top)
            return
        if t == "template_declaration":
            params = self.field(n, "parameters")
            saved = self.template_prefix
            self.template_prefix = "template" + collapse(self.text(params)) + " " if params is not None else "template<> "
            for ch in n.children:
                if ch.is_named and ch is not params and "comment" not in ch.type and ch.type != "template_parameter_list":
                    self.handle(ch, parent, out, doc, top)
            self.template_prefix = saved
            return
        if t == "linkage_specification":
            val = self.field(n, "value")
            saved = self.extern_c
            self.extern_c = saved or (val is not None and '"C"' in self.text(val))
            body = self.field(n, "body")
            if body is not None:
                if body.type in ("declaration_list",):
                    self.visit(body, parent, out, top)
                else:
                    self.handle(body, parent, out, doc, top)
            self.extern_c = saved
            return
        if t == "export_statement":
            src = self.field(n, "source")
            if src is not None:
                spec = self.text(src).strip("'\"`")
                self.mod.imports.append(Imp(spec=spec, kind="reexport", line=self.row(n), text=clip(self.text(n), 160)))
            decl = self.field(n, "declaration")
            saved_exp = self.export_prefix
            self.export_prefix = (collapse(self.b[n.start_byte:decl.start_byte].decode("utf-8", "replace")) + " ") if decl is not None else ""
            self.visit(n, parent, out, top)
            self.export_prefix = saved_exp
            return
        if t == "mod_item" and self.lang == "rust" and self.field(n, "body") is None:
            nm = self.field(n, "name")
            if nm is not None:
                self.mod.imports.append(Imp(spec=self.text(nm), kind="mod", line=self.row(n), text=clip(self.text(n), 80)))
            return
        if t == "type_spec" and self.lang == "go":
            self.go_type(n, parent, out, doc)
            return
        if cfg.is_class(t):
            self.klass(n, parent, out, doc)
            return
        if cfg.is_func(t):
            self.func(n, parent, out, doc)
            return
        if t in cfg.vars:
            self.vars(n, parent, out, doc, top)
            return
        if t in cfg.wrappers:
            self.visit(n, parent, out, top)
            return
        if t == "expression_statement" and self.lang in ("javascript", "typescript", "tsx") and top:
            self.js_expr(n, out)
            return
        if top and parent is None:
            self.mod.unrec[t] = self.mod.unrec.get(t, 0) + 1
            if t == "expression_statement":
                calls = self.scan_calls(n)
                self.mod.top_calls += calls[:3]

    # -- imports -----------------------------------------------------------
    def add_import(self, n):
        t = n.type
        full = collapse(self.text(n))
        imp = Imp(spec="", line=self.row(n), text=clip(full, 160))
        if self.lang in ("javascript", "typescript", "tsx"):
            src = self.field(n, "source")
            if src is None:
                for c in n.children:
                    if c.type == "string":
                        src = c
                        break
            if src is None:
                return
            imp.spec = self.text(src).strip("'\"`")
        elif self.lang in ("c", "cpp"):
            p = self.field(n, "path")
            if p is None:
                return
            raw = self.text(p)
            if raw.startswith("<"):
                imp.kind, imp.spec = "include-sys", raw.strip("<>")
            else:
                imp.kind, imp.spec = "include-local", raw.strip('"')
        elif self.lang == "go":
            p = self.field(n, "path")
            if p is None:
                return
            imp.spec = self.text(p).strip('"`')
            a = self.field(n, "name")
            imp.alias = self.text(a) if a is not None else ""
        elif self.lang == "rust":
            a = self.field(n, "argument")
            imp.kind, imp.spec = "use", collapse(self.text(a)) if a is not None else ""
        else:   # java / kotlin / c# / generic
            s = re.sub(r"^\s*(?:import|using|include|require)\s+(?:static\s+)?", "", full)
            s = re.sub(r";\s*$", "", s).split(" as ")[0].strip().strip("'\"")
            imp.spec = s
            if self.lang == "c_sharp":
                imp.kind = "using"
        if imp.spec:
            self.mod.imports.append(imp)

    # -- containers --------------------------------------------------------
    def body_of(self, n):
        b = self.field(n, "body")
        if b is not None:
            return b
        for c in n.children:
            if c.type in self.cfg.bodies:
                return c
        return None

    def clean_text(self, n, end: int) -> str:
        spans: List[Tuple[int, int]] = []
        stack = [n]
        while stack:
            c = stack.pop()
            for ch in c.children:
                if ch.start_byte >= end:
                    continue
                ty = ch.type
                if "comment" in ty or ty.startswith("preproc"):
                    spans.append((ch.start_byte, ch.end_byte))
                elif ch.child_count:
                    stack.append(ch)
        if not spans:
            return self.b[n.start_byte:end].decode("utf-8", "replace")
        spans.sort()
        parts: List[bytes] = []
        pos = n.start_byte
        for s0, e0 in spans:
            if s0 >= pos:
                parts.append(self.b[pos:s0])
                parts.append(b" ")
                pos = e0
        parts.append(self.b[pos:end])
        return b"".join(parts).decode("utf-8", "replace")

    def header(self, n, body) -> str:
        end = body.start_byte if (body is not None and body.start_byte > n.start_byte) else n.end_byte
        return fit_header(self.clean_text(n, end))

    def c_decl_name(self, d) -> str:
        for _ in range(14):
            if d is None:
                return ""
            if d.type in ("identifier", "field_identifier", "qualified_identifier", "destructor_name",
                          "operator_name", "type_identifier", "namespace_identifier", "operator_cast"):
                return collapse(self.text(d))
            nxt = self.field(d, "declarator")
            if nxt is None:
                for c in d.children:
                    if c.is_named and ("declarator" in c.type or c.type in NAME_TYPES):
                        nxt = c
                        break
            d = nxt
        return ""

    def name_of(self, n) -> str:
        nm = self.field(n, "name")
        if nm is not None:
            return collapse(self.text(nm))
        if self.lang in ("c", "cpp"):
            d = self.field(n, "declarator")
            if d is not None:
                return self.c_decl_name(d)
        if n.type == "impl_item":
            ty = self.field(n, "type")
            return collapse(self.text(ty)) if ty is not None else "impl"
        for c in n.children:
            if c.type in NAME_TYPES:
                return collapse(self.text(c))
            if c.type == "variable_declaration":
                for cc in c.children:
                    if cc.type in NAME_TYPES:
                        return collapse(self.text(cc))
        return ""

    def klass(self, n, parent, out, doc):
        t = n.type
        body = self.body_of(n)
        if body is None and t in ("class_specifier", "struct_specifier", "union_specifier", "enum_specifier",
                                  "namespace_definition") and self.lang in ("c", "cpp"):
            return      # forward declaration or use of a type, not a definition
        kind = KIND_MAP.get(t) or ("class" if self.lang not in TS_CFGS else "class")
        if self.cfg.rx and not t in KIND_MAP:
            for k in ("interface", "struct", "trait", "enum", "object", "protocol", "record", "impl", "module", "namespace"):
                if k in t:
                    kind = {"protocol": "interface", "record": "class", "module": "namespace"}.get(k, k)
                    break
        name = self.name_of(n) or "<anon>"
        hdr = self.export_prefix + self.template_prefix + self.header(n, body)
        self.export_prefix = ""
        if t == "file_scoped_namespace_declaration":
            hdr = clip(self.header(n, None), 200).rstrip(";").strip()
        sym = Sym(kind, name, hdr, self.row(n), self.erow(n), doc=doc, has_body=body is not None or t == "file_scoped_namespace_declaration")
        sym.access = self.access
        out.append(sym)
        if kind == "namespace" and self.lang == "c_sharp":
            self.mod.pkg = (self.mod.pkg + "," if self.mod.pkg else "") + name
        saved_access, saved_tpl = self.access, self.template_prefix
        self.template_prefix = ""
        self.access = "private" if t in ("class_specifier",) else ("public" if t in ("struct_specifier", "union_specifier") else "")
        if body is not None:
            self.visit(body, sym, sym.children, False)
            if kind == "enum" or body.type in ("enum_class_body", "enum_body", "enum_variant_list", "enumerator_list",
                                               "enum_member_declaration_list"):
                mem: List[str] = []
                for c in body.children:
                    if not c.is_named or "comment" in c.type:
                        continue
                    ct = c.type
                    if "attribute" in ct or "annotation" in ct or "decorator" in ct or ct.startswith("preproc"):
                        continue
                    if self.cfg.is_func(ct) or self.cfg.is_class(ct) or ct in self.cfg.vars or ct in self.cfg.wrappers:
                        continue
                    mem.append(clip(self.name_of(c) or self.text(c), 30))
                if mem:
                    sym.kind = "enum"
                    sym.value = ", ".join(mem[:24]) + (", /* ... */" if len(mem) > 24 else "")
        elif t == "file_scoped_namespace_declaration":
            self.visit(n, sym, sym.children, False)
        self.access, self.template_prefix = saved_access, saved_tpl

    def go_type(self, n, parent, out, doc):
        name = self.name_of(n)
        ty = self.field(n, "type")
        tt = ty.type if ty is not None else ""
        if tt == "struct_type":
            sym = Sym("struct", name, f"type {name} struct", self.row(n), self.erow(n), doc=doc)
            for c in ty.children:
                if c.type == "field_declaration_list":
                    for f in c.children:
                        if f.type == "field_declaration":
                            nm = self.field(f, "name")
                            sym.children.append(Sym("field", self.text(nm) if nm is not None else collapse(self.text(f))[:30],
                                                    clip(self.text(f), 100), self.row(f), self.erow(f)))
        elif tt == "interface_type":
            sym = Sym("interface", name, f"type {name} interface", self.row(n), self.erow(n), doc=doc)
            for c in ty.children:
                if c.type in ("method_elem", "method_spec"):
                    nm = self.field(c, "name")
                    sym.children.append(Sym("method", self.text(nm) if nm is not None else "?", clip(self.text(c), 120),
                                            self.row(c), self.erow(c), has_body=False))
        else:
            sym = Sym("type", name, clip(f"type {name} " + (self.text(ty) if ty is not None else ""), 140),
                      self.row(n), self.erow(n), doc=doc, has_body=False)
        out.append(sym)

    # -- functions ---------------------------------------------------------
    def func(self, n, parent, out, doc):
        body = self.body_of(n)
        name = self.name_of(n) or "<anon>"
        if self.lang == "go" and n.type == "method_declaration":
            rc = self.field(n, "receiver")
            if rc is not None:
                m = re.search(r"\*?\s*([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*\)?\s*$", collapse(self.text(rc)).rstrip(")").strip())
                if m:
                    name = f"{m.group(1)}.{name}"
        hdr = self.export_prefix + self.template_prefix + self.header(n, body)
        self.export_prefix = ""
        if self.extern_c and 'extern "C"' not in hdr:
            hdr = 'extern "C" ' + hdr
        in_container = parent is not None and parent.kind in CONTAINER_KINDS and parent.kind != "namespace"
        sym = Sym("method" if in_container or "." in name or "::" in name else "func", name, hdr,
                  self.row(n), self.erow(n), doc=doc, has_body=body is not None)
        sym.access = self.access
        sym.exported = self.is_exported(hdr)
        if body is not None:
            self.scan(body, sym)
            sym.value = self.expr_body(body)
        out.append(sym)

    def expr_body(self, body) -> str:
        txt = collapse(self.text(body))
        if body.type == "function_body" and txt.startswith("="):
            return clip(txt, 52)
        if body.type == "arrow_expression_clause":
            return clip(txt, 52)
        return ""

    def is_exported(self, hdr: str) -> bool:
        return self.extern_c or bool(re.search(r"dllexport|JNIEXPORT|visibility\(\"default\"\)|EXPORT\b|__attribute__\(\(visibility", hdr))

    def scan(self, body, sym: Sym):
        calls: Set[str] = set()
        raises: Set[str] = set()
        stack = [body]
        cfg = self.cfg
        while stack:
            n = stack.pop()
            t = n.type
            if cfg.is_call(t):
                c = self.callee(n)
                if c:
                    calls.add(c)
            elif cfg.is_throw(t):
                r = self.thrown(n)
                if r:
                    raises.add(r)
            stack.extend(n.children)
        if self.lang in ("go", "rust") and "panic" in calls:
            raises.add("panic")
        sym.calls = sorted(calls)
        sym.raises = sorted(raises)
        sym.effects = classify_effects(calls, self.lang)

    def scan_calls(self, n) -> List[str]:
        tmp = Sym("func", "_")
        self.scan(n, tmp)
        return tmp.calls

    def callee(self, n) -> str:
        t = n.type
        if t in ("new_expression", "object_creation_expression"):
            ty = self.field(n, "constructor") or self.field(n, "type")
            return "new " + clip(self.text(ty), 60) if ty is not None else ""
        if t == "method_invocation":
            obj, nm = self.field(n, "object"), self.field(n, "name")
            if nm is None:
                return ""
            o = collapse(self.text(obj)) if obj is not None else ""
            if len(o) > 40 or "(" in o:
                o = "?"
            return f"{o}.{self.text(nm)}" if o else self.text(nm)
        if t == "macro_invocation":
            m = self.field(n, "macro")
            return (collapse(self.text(m)) + "!") if m is not None else ""
        fn = self.field(n, "function")
        if fn is None:
            for c in n.children:
                if c.is_named:
                    fn = c
                    break
        if fn is None:
            return ""
        s = collapse(self.text(fn)).replace("->", ".")
        if "(" in s or len(s) > 80:
            tail = re.split(r"[.>:]+", s)[-1]
            tail = re.sub(r"\W", "", tail)
            return "?." + tail if tail else ""
        return s

    def thrown(self, n) -> str:
        s = collapse(self.text(n))
        if n.type == "jump_expression" and not s.startswith("throw"):
            return ""
        m = re.search(r"\bnew\s+([\w.:]+)", s) or re.match(r"^throw\s+([\w.:]+)", s)
        return m.group(1) if m else "throw"

    # -- variables / fields / macros --------------------------------------
    def vars(self, n, parent, out, doc, top):
        t, lang = n.type, self.lang
        line, end = self.row(n), self.erow(n)
        exp = self.export_prefix
        self.export_prefix = ""
        if t in ("lexical_declaration", "variable_declaration") and lang in ("javascript", "typescript", "tsx"):
            kw = self.text(n).split(None, 1)[0] if self.text(n).strip() else "const"
            for d in n.children:
                if d.type != "variable_declarator":
                    continue
                nm = self.field(d, "name")
                val = self.field(d, "value")
                name = collapse(self.text(nm)) if nm is not None else "?"
                if val is not None and val.type == "call_expression":
                    fn = self.field(val, "function")
                    args = self.field(val, "arguments")
                    if fn is not None and self.text(fn) == "require" and args is not None:
                        m = STR_RE.search(self.text(args))
                        if m:
                            spec = m.group(1) if m.group(1) is not None else m.group(2)
                            self.mod.imports.append(Imp(spec=spec, kind="require", line=line, alias=name,
                                                        text=clip(self.text(n), 160)))
                            continue
                if val is not None and val.type in JS_FUNC_VALUES:
                    vb = self.field(val, "body")
                    end_b = vb.start_byte if vb is not None else val.end_byte
                    hdr = exp + fit_header(self.clean_text(n, end_b))
                    sym = Sym("func", name, hdr, line, end, doc=doc, has_body=vb is not None)
                    if vb is not None:
                        self.scan(vb, sym)
                        if vb.type != "statement_block":
                            sym.value = "=> " + clip(self.text(vb), 48)
                    out.append(sym)
                else:
                    v = collapse(self.text(val)) if val is not None else ""
                    decl = f"{kw} {name}" + (f" = {v}" if v else "")
                    sig = exp + elide_value(decl, 56, lang)
                    out.append(Sym("const" if kw == "const" else "var", name, sig, line, end, doc=doc, value=v[:48]))
            return
        if t == "preproc_def" or t == "preproc_function_def":
            nm = self.field(n, "name")
            val = self.field(n, "value")
            params = self.field(n, "parameters")
            name = self.text(nm) if nm is not None else "?"
            sig = "#define " + name + (collapse(self.text(params)) if params is not None else "")
            v = collapse(self.text(val)) if val is not None else ""
            if v:
                sig += " " + (v if len(v) <= 40 else "...")
            out.append(Sym("macro", name, sig, line, end, doc=doc, has_body=False))
            return
        if lang in ("c", "cpp") and t in ("declaration", "field_declaration"):
            try:
                decls = list(n.children_by_field_name("declarator"))
            except Exception:
                d0 = self.field(n, "declarator")
                decls = [d0] if d0 is not None else []
            prefix = ""
            if len(decls) > 1:          # "int a = 1, b = 2;": shared type/specifiers + one declarator each
                prefix = collapse(self.clean_text(n, decls[0].start_byte)).rstrip()
            for i, d in enumerate(decls):
                probe = d
                is_proto = False
                for _ in range(8):
                    if probe is None:
                        break
                    if probe.type == "function_declarator":
                        is_proto = True
                        break
                    probe = self.field(probe, "declarator")
                name = self.c_decl_name(d)
                if not name:
                    continue
                if len(decls) == 1:
                    raw = self.clean_text(n, n.end_byte)
                    l0, l1 = line, end
                else:
                    raw = prefix + " " + collapse(self.clean_text(d, d.end_byte)) + ";"
                    l0 = line if i == 0 else self.row(d)
                    l1 = end if i == len(decls) - 1 else self.erow(d)
                hdr = fit_header(raw) if is_proto else elide_value(raw, 120, lang)
                if is_proto and self.extern_c and 'extern "C"' not in hdr:
                    hdr = 'extern "C" ' + hdr
                if is_proto:
                    in_c = parent is not None and parent.kind in CONTAINER_KINDS and parent.kind != "namespace"
                    sym = Sym("method" if in_c else "func", name, self.template_prefix + hdr, l0, l1, doc=doc, has_body=False)
                    sym.exported = self.is_exported(hdr)
                else:
                    sym = Sym("field" if parent is not None and parent.kind in CONTAINER_KINDS else "var", name, hdr, l0, l1, doc=doc, has_body=False)
                sym.access = self.access
                out.append(sym)
            return
        if t == "type_definition" or t == "alias_declaration":
            d = self.field(n, "declarator") or self.field(n, "name")
            name = self.c_decl_name(d) if d is not None else ""
            out.append(Sym("type", name or "?", clip(self.text(n), 140), line, end, doc=doc, has_body=False))
            return
        # generic member / variable declaration
        name = self.decl_name(n) or "?"
        if lang == "go" and t in ("const_spec", "var_spec"):
            kw = "const" if t == "const_spec" else "var"
            out.append(Sym("const" if kw == "const" else "var", name, f"{kw} " + elide_value(self.text(n), 110, lang), line, end, doc=doc, has_body=False))
            return
        txt = exp + elide_value(self.clean_text(n, n.end_byte), 120, lang)
        kind = "type" if t in ("type_alias_declaration", "type_item") else \
               ("const" if t in ("const_item", "const_spec", "constant_declaration") else
                ("field" if (parent is not None and parent.kind in CONTAINER_KINDS) else "var"))
        sym = Sym(kind, name, txt, line, end, doc=doc, has_body=False)
        sym.access = self.access
        out.append(sym)

    def decl_name(self, n) -> str:
        nm = self.field(n, "name")
        if nm is not None:
            return collapse(self.text(nm))
        dcl = self.field(n, "declarator")
        if dcl is not None:
            dn = self.field(dcl, "name")
            if dn is not None:
                return collapse(self.text(dn))
            return collapse(self.text(dcl)).split("=")[0].strip()
        queue = list(n.children)
        for _ in range(60):
            if not queue:
                break
            c = queue.pop(0)
            if c.type in ("variable_declarator", "const_spec", "var_spec", "init_declarator"):
                dn = self.field(c, "name") or self.field(c, "declarator")
                if dn is not None:
                    return collapse(self.text(dn)).split("=")[0].strip()
                for cc in c.children:
                    if cc.type in NAME_TYPES:
                        return collapse(self.text(cc))
            elif c.type in ("variable_declaration", "variable_declaration_list"):
                decls = [cc for cc in c.children if cc.type == "variable_declarator"]
                if decls:
                    queue = decls + queue
                else:
                    for cc in c.children:
                        if cc.type in NAME_TYPES:
                            return collapse(self.text(cc))
        return self.name_of(n)

    def js_expr(self, n, out):
        e = n.children[0] if n.children else None
        if e is not None and e.type == "assignment_expression":
            left = self.field(e, "left")
            right = self.field(e, "right")
            lt = collapse(self.text(left)) if left is not None else ""
            if lt == "module.exports" or lt.startswith("exports."):
                if right is not None and right.type in JS_FUNC_VALUES:
                    vb = self.field(right, "body")
                    end_b = vb.start_byte if vb is not None else right.end_byte
                    hdr = fit_header(self.clean_text(n, end_b))
                    sym = Sym("func", lt, hdr, self.row(n), self.erow(n), has_body=vb is not None)
                    if vb is not None:
                        self.scan(vb, sym)
                        if vb.type != "statement_block":
                            sym.value = "=> " + clip(self.text(vb), 48)
                    out.append(sym)
                    return
                names: List[str] = []
                if right is not None and right.type == "object":
                    for c in right.children:
                        if c.type in ("shorthand_property_identifier", "pair", "method_definition"):
                            k = self.field(c, "key") or self.field(c, "name") or c
                            names.append(collapse(self.text(k)))
                rt = collapse(self.text(right)) if right is not None else ""
                if names and len(names) <= 12:
                    sig = f"{lt} = " + "{ " + ", ".join(names) + " }"
                elif rt and len(rt) <= 48:
                    sig = f"{lt} = {rt}"
                elif names:
                    sig = f"{lt} = " + "{ " + ", ".join(names[:12]) + " }  /* +" + str(len(names) - 12) + " more */"
                else:
                    sig = f"{lt} = null /*...*/"
                out.append(Sym("export", lt, sig, self.row(n), self.erow(n), has_body=False))
                return
        calls = self.scan_calls(n)
        self.mod.top_calls += calls[:3]
        if len(self.mod.stmts) < 40:
            self.mod.stmts.append((self.row(n), clip(self.text(n).split("\n")[0].strip(), 100)))


# =============================================================================
# parsing driver
# =============================================================================

def parse_one(fr: FileRec, use_ts: bool) -> Tuple[Optional[Module], str]:
    try:
        with open(lp(fr.abs), "rb") as fh:
            data = fh.read()
    except OSError:
        return None, "unreadable"
    if b"\x00" in data[:4096]:
        return None, "binary"
    if data.startswith(b"\xef\xbb\xbf"):
        data = data[3:]
    data = data.replace(b"\r\n", b"\n")
    text = data.decode("utf-8", "replace")
    mod: Optional[Module] = None
    if fr.lang == "python":
        try:
            mod = PyExtractor(text, fr.rel).run()
        except (SyntaxError, ValueError, RecursionError, MemoryError) as e:
            mod = regex_extract(text, fr.rel, "python", f"python ast failed ({type(e).__name__}); regex fallback")
    else:
        parser = get_ts_parser(fr.lang) if use_ts else None      # any language: per-language wheels OR tree-sitter-language-pack
        if parser is not None:
            try:
                mod = TSExtractor(parser, fr.lang, data, fr.rel).run()
            except Exception as e:  # never let one file kill the run
                mod = regex_extract(text, fr.rel, fr.lang, f"tree-sitter failed ({type(e).__name__}); regex fallback")
        else:
            note = f"no tree-sitter grammar installed for {fr.lang}" if fr.lang in TS_PACKAGES else ""
            mod = regex_extract(text, fr.rel, fr.lang, note)
    mod.text = text_facts(text, fr.lang)
    mod.lines = text.count("\n") + 1
    return mod, ""


# =============================================================================
# import resolution
# =============================================================================

try:
    STDLIB = set(sys.stdlib_module_names)  # type: ignore[attr-defined]
except AttributeError:   # Python < 3.10
    STDLIB = set("abc argparse array ast asyncio base64 binascii bisect builtins calendar cmath collections "
                 "concurrent configparser contextlib copy csv ctypes dataclasses datetime decimal difflib dis "
                 "email enum errno fcntl fnmatch fractions functools gc getpass gettext glob gzip hashlib heapq "
                 "hmac html http imaplib importlib inspect io ipaddress itertools json keyword linecache locale "
                 "logging lzma math mimetypes multiprocessing numbers operator os pathlib pickle pkgutil platform "
                 "plistlib pprint queue random re readline reprlib resource sched secrets select selectors shelve "
                 "shlex shutil signal site smtplib socket sqlite3 ssl stat statistics string struct subprocess "
                 "sys sysconfig tarfile tempfile textwrap threading time timeit tkinter token tokenize traceback "
                 "types typing unicodedata unittest urllib uuid venv warnings weakref webbrowser winreg xml zipfile "
                 "zipimport zlib".split())

JS_EXTS = [".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs", ".d.ts"]
SRC_EXTS_BY_LANG = {"java": [".java"], "kotlin": [".kt", ".kts", ".java"], "scala": [".scala", ".java"],
                    "groovy": [".groovy"], "ruby": [".rb"], "php": [".php"], "lua": [".lua"], "dart": [".dart"],
                    "swift": [".swift"], "go": [".go"], "rust": [".rs"], "c_sharp": [".cs"]}


def posix_norm(p: str) -> str:
    out: List[str] = []
    for part in p.split("/"):
        if part in ("", "."):
            continue
        if part == "..":
            if not out:
                return "../" + "/".join(out)   # escapes the project root
            out.pop()
        else:
            out.append(part)
    return "/".join(out)


def dirname(p: str) -> str:
    return p.rsplit("/", 1)[0] if "/" in p else ""


def closest(src: str, cands: List[str]) -> str:
    sp = src.split("/")

    def score(c: str):
        cp = c.split("/")
        n = 0
        for a, b in zip(sp, cp):
            if a != b:
                break
            n += 1
        return (-n, len(cp), c)

    return sorted(cands, key=score)[0]


class Index:
    def __init__(self, mods: Dict[str, Module], all_files: Dict[str, int], root: str):
        self.mods, self.all_files, self.root = mods, all_files, root
        self.paths = sorted(mods)
        self.suffix: Dict[str, List[str]] = defaultdict(list)
        for p in self.paths:
            parts = p.split("/")
            for i in range(len(parts)):
                self.suffix["/".join(parts[i:])].append(p)
        self.all_suffix: Dict[str, List[str]] = defaultdict(list)
        self.basenames: Dict[str, List[str]] = defaultdict(list)
        for p in sorted(all_files):
            parts = p.split("/")
            self.basenames[parts[-1]].append(p)
            for i in range(len(parts)):
                self.all_suffix["/".join(parts[i:])].append(p)
        self.py: Dict[str, str] = {}
        init_dirs = {dirname(p) for p in self.paths if p.rsplit("/", 1)[-1] in ("__init__.py", "__init__.pyi")}
        for p in self.paths:
            if mods[p].lang != "python":
                continue
            parts = p.split("/")
            stem = parts[-1].rsplit(".", 1)[0]
            i = len(parts) - 1
            j = i
            while j > 0 and "/".join(parts[:j]) in init_dirs:
                j -= 1
            names = []
            comps = parts[j:i] + ([] if stem == "__init__" else [stem])
            if comps:
                names.append(".".join(comps))
            comps2 = parts[:i] + ([] if stem == "__init__" else [stem])
            if comps2:
                names.append(".".join(comps2))
            for nm in names:
                self.py.setdefault(nm, p)
        # suffix names for src/ layouts and sub-apps put on sys.path; exact names above always win
        for p in sorted(self.paths, key=lambda x: ("src" not in x.split("/")[:-1], x.count("/"), x)):
            if mods[p].lang != "python":
                continue
            parts = p.split("/")
            stem = parts[-1].rsplit(".", 1)[0]
            comps = parts[:-1] + ([] if stem == "__init__" else [stem])
            for k in range(1, len(comps)):
                # a lone name is only safe directly under src/ (else 'logging' etc. would hijack stdlib imports)
                if len(comps) - k >= 2 or comps[k - 1] == "src":
                    self.py.setdefault(".".join(comps[k:]), p)
        self.pkg_files: Dict[str, List[str]] = defaultdict(list)
        self.dir_files: Dict[str, List[str]] = defaultdict(list)
        for p in self.paths:
            m = mods[p]
            for pk in (m.pkg.split(",") if m.pkg else []):
                self.pkg_files[pk.strip()].append(p)
            self.dir_files[dirname(p)].append(p)
        self.go_mods: List[Tuple[str, str]] = []
        for rel in sorted(all_files):
            if rel.rsplit("/", 1)[-1] == "go.mod":
                try:
                    with open(lp(os.path.join(root, rel)), "r", encoding="utf-8", errors="replace") as fh:
                        mm = re.search(r"^\s*module\s+(\S+)", fh.read(), re.M)
                    if mm:
                        self.go_mods.append((dirname(rel), mm.group(1)))
                except OSError:
                    pass

    def py_file(self, base: str) -> Optional[str]:
        for c in (base + ".py", base + "/__init__.py", base + ".pyi", base + "/__init__.pyi"):
            if c in self.mods:
                return c
        return None

    # -- per language ------------------------------------------------------
    def resolve_python(self, mod: Module, imp: Imp) -> Tuple[List[str], str]:
        tgts: List[str] = []
        names = [n.split(" as ")[0] for n in imp.names]
        aliases = [n.split(" as ")[1] if " as " in n else n.split(" as ")[0] for n in imp.names]
        if imp.level > 0:
            parts = mod.path.split("/")[:-1]
            up = imp.level - 1
            if up > len(parts):
                return [], ""
            base = parts[: len(parts) - up]
            sp = imp.spec.split(".") if imp.spec else []
            cand = "/".join(base + sp)
            f = self.py_file(cand) if (base or sp) else None
            if f:
                tgts.append(f)
            for nm, al in zip(names, aliases):
                sub = self.py_file(cand + "/" + nm if cand else nm)
                if sub:
                    tgts.append(sub)
                    mod.py_alias[al] = sub
                elif f:
                    mod.py_from[al] = (f, nm)
            return list(dict.fromkeys(tgts)), ""
        spec = imp.spec
        parts = spec.split(".")
        found = None
        for k in range(len(parts), 0, -1):
            nm = ".".join(parts[:k])
            if nm in self.py:
                found = self.py[nm]
                break
        if found:
            tgts.append(found)
            if imp.kind == "import":
                for a in imp.names:
                    nm, _, al = a.partition(" as ")
                    if al and nm in self.py:
                        mod.py_alias[al.strip()] = self.py[nm]
            else:
                for nm, al in zip(names, aliases):
                    subname = spec + "." + nm
                    if subname in self.py:
                        tgts.append(self.py[subname])
                        mod.py_alias[al] = self.py[subname]
                    else:
                        mod.py_from[al] = (found, nm)
            return list(dict.fromkeys(tgts)), ""
        top = parts[0]
        if top in ("", "__future__"):
            return [], ""
        if imp.kind == "from":
            for nm, al in zip(names, aliases):
                mod.py_ext_alias[al] = f"{spec}.{nm}"
        else:
            for a in imp.names:
                nm, _, al = a.partition(" as ")
                mod.py_ext_alias[(al or nm.split(".")[0]).strip()] = nm if al else nm.split(".")[0]
        return [], ("std:" + top) if top in STDLIB else top

    def resolve_js(self, mod: Module, spec: str) -> Tuple[List[str], str]:
        exts = JS_EXTS if mod.lang in ("typescript", "tsx") else [".js", ".jsx", ".mjs", ".cjs", ".ts", ".tsx"]
        bases: List[str] = []
        if spec.startswith("."):
            bases = [posix_norm(dirname(mod.path) + "/" + spec)]
        elif spec.startswith("/"):
            bases = [spec.lstrip("/")]
        elif spec.startswith(("@/", "~/")):
            bases = ["src/" + spec[2:], spec[2:]]
        for b in bases:
            cands = [b] + [b + e for e in exts] + [b + "/index" + e for e in exts]
            if re.search(r"\.(?:js|jsx|mjs|cjs)$", b):
                stem = b.rsplit(".", 1)[0]
                cands += [stem + ".ts", stem + ".tsx"]
            for c in cands:
                if c in self.mods:
                    return [c], ""
            if any(c in self.all_files for c in cands):
                return [], ""       # points at a non-source asset (json/css/...)
        if bases:
            return [], ""
        parts = spec.split("/")
        name = "/".join(parts[:2]) if spec.startswith("@") else parts[0]
        return [], name

    def resolve_c(self, mod: Module, imp: Imp) -> Tuple[List[str], str]:
        spec = imp.spec
        for c in (posix_norm(dirname(mod.path) + "/" + spec), spec):
            if c in self.mods:
                return [c], ""
        lst = [p for p in self.suffix.get(spec, []) if p != mod.path]
        if lst:
            return [closest(mod.path, lst)], ""
        if imp.kind == "include-sys" and "/" in spec and spec.split("/")[0] not in ("sys", "linux", "bits", "asm", "netinet", "arpa", "net", "mach", "machine", "os"):
            return [], spec.split("/")[0]
        return [], ""


    def resolve_jvm(self, mod: Module, imp: Imp) -> Tuple[List[str], str]:
        spec = imp.spec.strip().rstrip(";").strip()
        if not spec:
            return [], ""
        if spec.endswith(".*"):
            files = [p for p in self.pkg_files.get(spec[:-2], []) if p != mod.path]
            return files[:25], ("" if files else ".".join(spec.split(".")[:2]))
        segs = spec.split(".")
        for k in range(len(segs), 0, -1):
            rel = "/".join(segs[:k])
            for ext in SRC_EXTS_BY_LANG.get(mod.lang, [".java", ".kt"]) + [".java", ".kt", ".scala"]:
                lst = [p for p in self.suffix.get(rel + ext, []) if p != mod.path]
                if lst:
                    return [closest(mod.path, lst)], ""
            pk, cls = ".".join(segs[:k - 1]), segs[k - 1]
            for p in self.pkg_files.get(pk, []):
                if p != mod.path and any(s.name == cls for s in self.mods[p].syms):
                    return [p], ""
        return [], ".".join(segs[:2])

    def resolve_go(self, mod: Module, imp: Imp) -> Tuple[List[str], str]:
        for root_dir, modname in self.go_mods:
            if imp.spec == modname or imp.spec.startswith(modname + "/"):
                rel = imp.spec[len(modname):].lstrip("/")
                d = posix_norm((root_dir + "/" if root_dir else "") + rel)
                files = [p for p in self.dir_files.get(d, []) if self.mods[p].lang == "go" and p != mod.path]
                return files[:25], ""
        return [], imp.spec.split("/")[0] if "." in imp.spec.split("/")[0] else "std:" + imp.spec.split("/")[0]

    def resolve_rust(self, mod: Module, imp: Imp) -> Tuple[List[str], str]:
        d = dirname(mod.path)
        stem = mod.path.rsplit("/", 1)[-1].rsplit(".", 1)[0]
        if imp.kind == "mod":
            bases = [d] if stem in ("main", "lib", "mod") else [d, (d + "/" if d else "") + stem]
            for b in bases:
                for c in (f"{b}/{imp.spec}.rs" if b else f"{imp.spec}.rs", f"{b}/{imp.spec}/mod.rs" if b else f"{imp.spec}/mod.rs"):
                    if c in self.mods:
                        return [c], ""
            return [], ""
        segs = [s for s in re.split(r"::|\{|\}|,|\s", imp.spec) if s]
        if not segs:
            return [], ""
        if segs[0] == "crate":
            cur = d
            while cur and f"{cur}/Cargo.toml" not in self.all_files:
                cur = dirname(cur)
            src = (cur + "/src") if cur else "src"
            found = None
            for seg in segs[1:]:
                nxt = None
                for c in (f"{src}/{seg}.rs", f"{src}/{seg}/mod.rs"):
                    if c in self.mods:
                        nxt = c
                        break
                if nxt is None:
                    break
                found = nxt
                src = f"{src}/{seg}"
            if not found:
                for c in (f"{(cur + '/src') if cur else 'src'}/lib.rs", f"{(cur + '/src') if cur else 'src'}/main.rs"):
                    if c in self.mods and c != mod.path:
                        found = c
                        break
            return ([found] if found and found != mod.path else []), ""
        if segs[0] in ("self", "super"):
            return [], ""
        return [], ("std:" + segs[0]) if segs[0] in ("std", "core", "alloc") else segs[0]

    def resolve_csharp(self, mod: Module, imp: Imp) -> Tuple[List[str], str]:
        files = [p for p in self.pkg_files.get(imp.spec, []) if p != mod.path]
        if files:
            return files[:25], ""
        return [], ("std:" + imp.spec) if imp.spec.startswith(("System", "Microsoft")) else imp.spec.split(".")[0]

    def resolve_generic(self, mod: Module, imp: Imp) -> Tuple[List[str], str]:
        spec = imp.spec.strip()
        if not spec:
            return [], ""
        exts = SRC_EXTS_BY_LANG.get(mod.lang, []) + [".rb", ".php", ".lua", ".dart", ".swift", ".sh", ".py", ".js"]
        rels = []
        if spec.startswith("."):
            rels.append(posix_norm(dirname(mod.path) + "/" + spec))
        else:
            rels += [spec.replace(".", "/"), spec.replace("::", "/").replace("\\", "/"), spec]
        for r in rels:
            for c in [r] + [r + e for e in exts]:
                if c in self.mods and c != mod.path:
                    return [c], ""
                lst = [p for p in self.suffix.get(c, []) if p != mod.path]
                if lst and "/" in c:
                    return [closest(mod.path, lst)], ""
                if lst and c.endswith(tuple(exts)):
                    return [closest(mod.path, lst)], ""
        return [], spec.split("/")[0].split(".")[0]


def resolve_imports(mods: Dict[str, Module], idx: Index) -> Dict[str, int]:
    stats = {"internal": 0, "external": 0, "unresolved_relative": 0}
    for path in idx.paths:
        mod = mods[path]
        for imp in mod.imports:
            lang = mod.lang
            if lang == "python":
                tg, ext = idx.resolve_python(mod, imp)
            elif lang in ("javascript", "typescript", "tsx"):
                tg, ext = idx.resolve_js(mod, imp.spec)
            elif lang in ("c", "cpp"):
                tg, ext = idx.resolve_c(mod, imp)
            elif lang in ("java", "kotlin", "scala", "groovy"):
                tg, ext = idx.resolve_jvm(mod, imp)
            elif lang == "go":
                tg, ext = idx.resolve_go(mod, imp)
            elif lang == "rust":
                tg, ext = idx.resolve_rust(mod, imp)
            elif lang == "c_sharp":
                tg, ext = idx.resolve_csharp(mod, imp)
            else:
                tg, ext = idx.resolve_generic(mod, imp)
            if tg:
                for t in tg:
                    if t != path:
                        mod.deps[t] = mod.deps.get(t, 0) + 1
                stats["internal"] += 1
            elif ext and not ext.startswith("std:"):
                mod.externals[ext] += 1
                stats["external"] += 1
            elif imp.level > 0:
                stats["unresolved_relative"] += 1
    empty_init = {p for p in idx.paths if mods[p].lang == "python" and p.rsplit("/", 1)[-1].startswith("__init__.")
                  and not mods[p].syms and not mods[p].imports}
    for p in idx.paths:
        for e in empty_init:
            if e in mods[p].deps and len(mods[p].deps) > 1:
                del mods[p].deps[e]
    return stats


# =============================================================================
# symbol tables and call resolution (static, approximate; '~' marks name-based guesses)
# =============================================================================

COMMON_NAMES = set("""get set add run start stop close open read write send update delete remove append insert items keys values
pop push join split strip format encode decode copy clear init main test call apply map filter reduce tostring equals hashcode
length size next then catch emit on off dispose build create load save parse render handle execute process reset show hide print
flush wait sleep lock unlock release acquire connect disconnect self cls __init__ __str__ __repr__ __enter__ __exit__ validate
find count index sort reverse extend put contains exists is_empty empty last first done cancel submit commit abort""".split())


@dataclass
class SymTab:
    top: Dict[str, Dict[str, str]]
    allq: Dict[str, Dict[str, Sym]]
    owner: Dict[Tuple[str, str], str]
    by_name: Dict[str, List[Tuple[str, str]]]


def build_symtab(mods: Dict[str, Module]) -> SymTab:
    top: Dict[str, Dict[str, str]] = {}
    allq: Dict[str, Dict[str, Sym]] = {}
    owner: Dict[Tuple[str, str], str] = {}
    by_name: Dict[str, List[Tuple[str, str]]] = defaultdict(list)
    for path in sorted(mods):
        m = mods[path]
        t: Dict[str, str] = {}
        a: Dict[str, Sym] = {}

        def rec(syms: List[Sym], prefix: str, container: str, ns_only: bool):
            for s in syms:
                q = f"{prefix}.{s.name}" if prefix else s.name
                s.qual = q
                a.setdefault(q, s)
                if ns_only:
                    t.setdefault(s.name, q)
                if container:
                    owner[(path, q)] = container
                if s.kind in ("func", "method", "class", "struct", "interface", "trait", "object", "enum", "impl"):
                    short = re.split(r"::|\.", s.name)[-1]
                    by_name[short].append((path, q))
                    if short != s.name:
                        by_name[s.name].append((path, q))
                if s.children:
                    is_ns = s.kind == "namespace"
                    rec(s.children, q, container if is_ns else q, ns_only and is_ns)

        rec(m.syms, "", "", True)
        top[path], allq[path] = t, a
    return SymTab(top, allq, owner, by_name)


def visible_modules(mod: Module, idx: Index) -> Set[str]:
    vis = set(mod.deps) | {mod.path}
    if mod.pkg and mod.lang in ("java", "kotlin", "scala", "c_sharp", "go"):
        for pk in mod.pkg.split(","):
            vis.update(idx.pkg_files.get(pk.strip(), []))
    if mod.lang == "go" or mod.lang in ("c", "cpp"):
        vis.update(idx.dir_files.get(dirname(mod.path), []))
    return vis


def resolve_calls(mods: Dict[str, Module], idx: Index, st: SymTab) -> Dict[str, int]:
    stats = {"calls": 0, "resolved": 0, "guessed": 0}

    def short_py(mod: Module, c: str) -> Optional[str]:
        parts = c.split(".")
        head = parts[0]
        rest = parts[1:]

        def member(M: str, name: str, more_parts: List[str]) -> Optional[str]:
            q = st.top[M].get(name)
            if not q:
                return None
            if more_parts and f"{q}.{more_parts[0]}" in st.allq[M]:
                q = f"{q}.{more_parts[0]}"
            return f"{M}:{q}"

        if head in mod.py_alias:
            return member(mod.py_alias[head], rest[0], rest[1:]) if rest else None
        if head in mod.py_from:
            M, orig = mod.py_from[head]
            return member(M, orig, rest)
        for k in range(len(parts) - 1, 0, -1):
            M = idx.py.get(".".join(parts[:k]))
            if M and M in mod.deps:
                return member(M, parts[k], parts[k + 1:])
        return None

    for path in idx.paths:
        mod = mods[path]
        vis = visible_modules(mod, idx)
        for q, s in walk_syms(mod.syms):
            if not s.calls:
                continue
            own = st.owner.get((path, s.qual or q), "")
            links: List[str] = []
            uses: List[str] = []
            for c in s.calls:
                stats["calls"] += 1
                tgt: Optional[str] = None
                guessed = False
                cc = c[4:] if c.startswith("new ") else c
                parts = re.split(r"\.|::", cc)
                head, last = parts[0], parts[-1]
                if mod.lang == "python":
                    if head in ("self", "cls") and own and len(parts) >= 2 and f"{own}.{parts[1]}" in st.allq[path]:
                        tgt = f"{path}:{own}.{parts[1]}"
                    elif head in st.top[path] and head not in mod.py_alias and head not in mod.py_from:
                        qn = st.top[path][head]
                        target_sym = st.allq[path].get(qn)
                        if target_sym is not None and target_sym.kind in ("func", "method", "class"):
                            if len(parts) > 1 and f"{qn}.{parts[1]}" in st.allq[path]:
                                qn = f"{qn}.{parts[1]}"
                            tgt = f"{path}:{qn}"
                    else:
                        tgt = short_py(mod, c)
                    if tgt is None and head in mod.py_ext_alias and not mod.py_ext_alias[head].split(".")[0] in STDLIB:
                        uses.append(mod.py_ext_alias[head] + ("." + ".".join(parts[1:]) if len(parts) > 1 else ""))
                        continue
                    if tgt is None and head in mod.py_ext_alias:
                        continue
                else:
                    if own and f"{own}.{last}" in st.allq[path] and len(parts) <= 2 and head in ("this", "self", "super", own.split(".")[-1], last):
                        tgt = f"{path}:{own}.{last}"
                    elif last in st.top[path] and len(parts) == 1:
                        tgt = f"{path}:{st.top[path][last]}"
                    else:
                        cands = []
                        for M in sorted(vis):
                            if M == path:
                                continue
                            if last in st.top[M]:
                                cands.append((M, st.top[M][last]))
                            else:
                                for (pp, qq) in st.by_name.get(last, []):
                                    if pp == M and "." in qq and len(parts) > 1:
                                        cands.append((pp, qq))
                        cands = sorted(set(cands))
                        if len(cands) == 1:
                            tgt = f"{cands[0][0]}:{cands[0][1]}"
                if tgt is None and len(parts) >= 2 and last.lower() not in COMMON_NAMES and len(last) >= 4:
                    cands2 = sorted(set(st.by_name.get(last, [])))
                    if len(cands2) == 1:
                        tgt = f"{cands2[0][0]}:{cands2[0][1]}"
                        guessed = True
                if tgt and tgt.split(":", 1)[0] == path and tgt.split(":", 1)[1] == (s.qual or q):
                    tgt = None     # direct self recursion adds nothing
                if tgt:
                    links.append(("~" if guessed else "") + tgt)
                    stats["guessed" if guessed else "resolved"] += 1
            s.links = sorted(set(links))
            s.ext_uses = sorted(set(uses))
    return stats


# =============================================================================
# cross-language links
# =============================================================================

def lang_group(lang: str) -> str:
    return {"javascript": "js", "typescript": "js", "tsx": "js", "c": "c++", "cpp": "c++"}.get(lang, lang)


def read_small(root: str, rel: str, limit: int = 400_000) -> str:
    try:
        with open(lp(os.path.join(root, rel)), "rb") as fh:
            return fh.read(limit).decode("utf-8", "replace")
    except OSError:
        return ""


def cmake_calls(text: str, names: str) -> Iterable[Tuple[str, str]]:
    """Yield (command, argument text) with balanced parentheses; quotes and # comments are honoured."""
    text = re.sub(r'("(?:[^"\\]|\\.)*")|#[^\n]*', lambda m: m.group(1) or "", text)
    for m in re.finditer(r"(?i)\b(%s)\s*\(" % names, text):
        depth, i, quoted = 1, m.end(), False
        while i < len(text):
            c = text[i]
            if c == "\\":
                i += 1
            elif c == '"':
                quoted = not quoted
            elif not quoted and c == "(":
                depth += 1
            elif not quoted and c == ")":
                depth -= 1
                if not depth:
                    yield m.group(1).lower(), text[m.end():i]
                    break
            i += 1


def find_artifacts(root: str, mods: Dict[str, Module], all_files: Dict[str, int]) -> Dict[str, Set[str]]:
    arts: Dict[str, Set[str]] = defaultdict(set)
    native_langs = ("c", "cpp", "rust", "go", "c_sharp", "java", "kotlin")

    def under(d: str, langs) -> Set[str]:
        pre = d + "/" if d else ""
        return {p for p, m in mods.items() if p.startswith(pre) and m.lang in langs}

    for p, m in mods.items():
        for nm in m.text.native_defs:
            arts[native_key(nm)].add(p)
    for rel in sorted(all_files):
        base = rel.rsplit("/", 1)[-1]
        d = dirname(rel)
        if base == "CMakeLists.txt" or base.endswith(".cmake"):
            text = read_small(root, rel)
            local: Dict[str, Set[str]] = {}
            for _, body in cmake_calls(text, "add_library|add_executable|pybind11_add_module|nanobind_add_module|python_add_library"):
                head = re.match(r"\s*([\w\-.]+)", body)
                if not head:
                    continue
                name, args = head.group(1), body[head.end():]
                srcs: Set[str] = set()
                for tok in re.split(r'[\s;<>:,"]+', args):      # also splits $<...:file.cpp> expressions
                    if re.search(r"\.(?:c|cc|cpp|cxx|c\+\+|h|hpp|hh|hxx|rs|go|cs)$", tok, re.I):
                        c = posix_norm((d + "/" if d else "") + tok)
                        if c in mods:
                            srcs.add(c)
                if not srcs:
                    srcs = under(d, ("c", "cpp"))
                local[name] = srcs
                arts[native_key(name)] |= srcs
            for _, body in cmake_calls(text, "set_target_properties"):
                head = re.match(r"\s*([\w\-.]+)", body)
                out = re.search(r'\bOUTPUT_NAME\s+"?([\w\-.]+)', body)
                if head and out and head.group(1) in local:
                    arts[native_key(out.group(1))] |= local[head.group(1)]
        elif base == "Cargo.toml":
            text = read_small(root, rel)
            names = re.findall(r"(?ms)^\[(?:lib|package)\][^\[]*?^name\s*=\s*\"([^\"]+)\"", text)
            for nm in names:
                for v in {nm, nm.replace("-", "_")}:
                    arts[native_key(v)] |= under(d, ("rust",))
        elif base == "binding.gyp":
            text = read_small(root, rel)
            for m in re.finditer(r"['\"]target_name['\"]\s*:\s*['\"](\w+)['\"]", text):
                chunk = text[m.end(): m.end() + 800]
                srcs = set()
                sm = re.search(r"['\"]sources['\"]\s*:\s*\[(.*?)\]", chunk, re.S)
                if sm:
                    for s in re.findall(r"['\"]([^'\"]+)['\"]", sm.group(1)):
                        c = posix_norm((d + "/" if d else "") + s)
                        if c in mods:
                            srcs.add(c)
                arts[native_key(m.group(1))] |= srcs or under(d, ("c", "cpp"))
        elif base == "setup.py":
            text = read_small(root, rel)
            for m in re.finditer(r"Extension\(\s*['\"]([\w.]+)['\"]\s*,\s*(?:sources\s*=\s*)?\[(.*?)\]", text, re.S):
                srcs = set()
                for s in re.findall(r"['\"]([^'\"]+)['\"]", m.group(2)):
                    c = posix_norm((d + "/" if d else "") + s)
                    if c in mods:
                        srcs.add(c)
                arts[native_key(m.group(1).split(".")[-1])] |= srcs
    return {k: v for k, v in arts.items() if v}


def resolve_file_ref(ref: str, from_path: str, idx: Index) -> Optional[str]:
    r = ref.replace("\\", "/")
    while r.startswith("./"):
        r = r[2:]
    if not r or r.startswith("/") or re.match(r"^[A-Za-z]:", r):
        r = r.split("/")[-1] if "/" in r else r
    cands = [posix_norm(dirname(from_path) + "/" + r), posix_norm(r)]
    for c in cands:
        if c in idx.all_files and c != from_path:
            return c
    r2 = posix_norm(r)
    if "/" in r2:
        lst = [p for p in idx.all_suffix.get(r2, []) if p != from_path]
        if lst:
            return closest(from_path, lst)
    base = r2.rsplit("/", 1)[-1]
    ext = os.path.splitext(base)[1].lower()
    lst = [p for p in idx.basenames.get(base, []) if p != from_path]
    if len(lst) == 1 and len(base) >= 5 and ext in SOURCE_REF_EXT:
        return lst[0]
    return None


def build_links(root: str, mods: Dict[str, Module], idx: Index) -> List[Link]:
    links: Dict[Tuple[str, str, str], Link] = {}

    def add(src: str, dst: str, kind: str, ev: str = "", ss: str = "", ds: str = ""):
        if src == dst:
            return
        k = (src, dst, kind) if kind != "ffi-call" else (src, dst, kind + ss + ds)
        if k not in links:
            links[k] = Link(src, dst, kind, clip(ev, 70), ss, ds)

    arts = find_artifacts(root, mods, idx.all_files)
    native_links: Set[Tuple[str, str]] = set()
    for p in idx.paths:
        m, tf = mods[p], mods[p].text
        for ref in sorted(tf.refs | tf.proc):
            key = native_key(ref)
            is_native = bool(NATIVE_NAME_RE.search(ref))
            if key in arts and (is_native or tf.ffi or ref in tf.proc) and not (m.lang in ("c", "cpp") and p in arts[key]):
                for dst in sorted(arts[key])[:8]:
                    add(p, dst, "subprocess" if (ref in tf.proc and ref.lower().endswith(".exe")) else "native-lib", ref)
                    native_links.add((p, dst))
                continue
            tgt = resolve_file_ref(ref, p, idx)
            if tgt and tgt not in m.deps:
                add(p, tgt, "subprocess" if ref in tf.proc else ("native-lib" if is_native else "file"), ref)
        if tf.ffi:
            for lit in sorted(tf.lits):
                key = native_key(lit)
                if key in arts:
                    for dst in sorted(arts[key])[:8]:
                        if dst != p:
                            add(p, dst, "native-lib", lit)
                            native_links.add((p, dst))
        # python / js import of a compiled extension that has no .py counterpart
        for imp in m.imports:
            if imp.kind in ("import", "from", "require") and imp.level == 0 and imp.spec:
                key = native_key(imp.spec.split(".")[0].split("/")[-1])
                if key in arts and imp.spec.split(".")[0] not in idx.py:
                    for dst in sorted(arts[key])[:8]:
                        if dst != p:
                            add(p, dst, "native-lib", f"import {imp.spec}")
                            native_links.add((p, dst))
    # symbol-level FFI calls
    exports_of: Dict[str, Set[str]] = {}
    for dst in {d for _, d in native_links}:
        names = set(mods[dst].text.exports)
        for q, s in walk_syms(mods[dst].syms):
            if s.kind in ("func", "method") and s.exported:
                names.add(s.name.split("::")[-1])
        exports_of[dst] = names
    for (src, dst) in sorted(native_links):
        for q, s in walk_syms(mods[src].syms):
            for c in s.calls:
                last = re.split(r"\.|::", c)[-1]
                if last in exports_of.get(dst, ()):
                    add(src, dst, "ffi-call", c, q, last)
                    tag = f"ffi:{dst}:{last}"
                    s.links = [x for x in s.links if not (x.startswith("~" + dst + ":") and x.endswith(last))]
                    if tag not in s.links:
                        s.links.append(tag)
                        s.links.sort()
    # http routes
    defs: Dict[str, List[str]] = defaultdict(list)
    for p in idx.paths:
        for r in mods[p].text.routes_def:
            defs[r].append(p)
    for p in idx.paths:
        for u in sorted(mods[p].text.routes_use):
            segs = u.strip("/").split("/")
            for k in range(len(segs), 0, -1):
                pref = "/" + "/".join(segs[:k])
                for o in defs.get(pref, []):
                    add(p, o, "http", u)
    # shared distinctive names across languages
    lit_files: Dict[str, List[str]] = defaultdict(list)
    for p in idx.paths:
        for lit in mods[p].text.lits:
            lit_files[lit].append(p)
    for lit in sorted(lit_files):
        ps = lit_files[lit]
        sizes = Counter(lang_group(mods[p].lang) for p in ps)
        # one side must be narrow (<= 3 files); the other may be a busy UI consumer, within reason
        if len(sizes) >= 2 and min(sizes.values()) <= 3 and len(ps) <= 12:
            for i, a in enumerate(ps):
                for b in ps[i + 1:]:
                    if lang_group(mods[a].lang) != lang_group(mods[b].lang):
                        add(min(a, b), max(a, b), "shared-name", lit)
    return sorted(links.values(), key=lambda l: (l.kind, l.src, l.dst, l.evidence, l.src_sym))


# =============================================================================
# graph: ranking and cycles
# =============================================================================

def pagerank(nodes: List[str], edges: Dict[str, Dict[str, int]], d: float = 0.85, iters: int = 60) -> Dict[str, float]:
    n = len(nodes)
    if n == 0:
        return {}
    rank = {x: 1.0 / n for x in nodes}
    out_w = {x: float(sum(edges.get(x, {}).values())) for x in nodes}
    for _ in range(iters):
        new = {x: (1.0 - d) / n for x in nodes}
        dangling = sum(rank[x] for x in nodes if out_w[x] == 0)
        for x in nodes:
            new[x] += d * dangling / n
        for x in nodes:
            if out_w[x]:
                share = d * rank[x] / out_w[x]
                for y, w in sorted(edges[x].items()):
                    if y in new:
                        new[y] += share * w
        rank = new
    return rank


def find_cycles(nodes: List[str], edges: Dict[str, Dict[str, int]]) -> List[List[str]]:
    index: Dict[str, int] = {}
    low: Dict[str, int] = {}
    on: Set[str] = set()
    stack: List[str] = []
    out: List[List[str]] = []
    counter = 0
    for start in nodes:
        if start in index:
            continue
        work = [(start, iter(sorted(edges.get(start, {}))))]
        index[start] = low[start] = counter
        counter += 1
        stack.append(start)
        on.add(start)
        while work:
            v, it = work[-1]
            adv = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    on.add(w)
                    work.append((w, iter(sorted(edges.get(w, {})))))
                    adv = True
                    break
                elif w in on:
                    low[v] = min(low[v], index[w])
            if adv:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                if len(comp) > 1:
                    out.append(sorted(comp))
    return sorted(out, key=lambda c: (-len(c), c))


# =============================================================================
# manifests (declared deps, scripts, targets)
# =============================================================================

def read_manifests(root: str, all_files: Dict[str, int]) -> List[str]:
    lines: List[str] = []
    other_build: List[str] = []
    for rel in sorted(all_files):
        base = rel.rsplit("/", 1)[-1]
        depth = rel.count("/")
        if depth > 3:
            continue
        if base == "package.json":
            try:
                j = json.loads(read_small(root, rel))
            except ValueError:
                continue
            deps = sorted((j.get("dependencies") or {}).keys())
            dev = sorted((j.get("devDependencies") or {}).keys())
            scr = j.get("scripts") or {}
            lines.append(f"{rel}: name={j.get('name', '?')} main={j.get('main', '-')}"
                         + (f" bin={','.join(sorted(j['bin']) if isinstance(j.get('bin'), dict) else [str(j.get('bin'))])}" if j.get("bin") else ""))
            if scr:
                lines.append("  scripts: " + more([f"{k}=`{clip(str(v), 50)}`" for k, v in sorted(scr.items())], 10))
            if deps:
                lines.append("  deps: " + more(deps, 30))
            if dev:
                lines.append(f"  devDeps: {len(dev)} ({more(dev, 8)})")
        elif base in ("pyproject.toml", "Cargo.toml"):
            text = read_small(root, rel)
            data = None
            try:
                import tomllib  # type: ignore
                data = tomllib.loads(text)
            except Exception:
                data = None
            if data is not None:
                if base == "pyproject.toml":
                    pr = data.get("project", {})
                    deps = [re.split(r"[<>=!~\[; ]", x, 1)[0] for x in pr.get("dependencies", [])]
                    tp = data.get("tool", {}).get("poetry", {})
                    deps += [k for k in tp.get("dependencies", {}) if k != "python"]
                    scripts = sorted(list((pr.get("scripts") or {}).keys()) + list((tp.get("scripts") or {}).keys()))
                    lines.append(f"{rel}: name={pr.get('name') or tp.get('name', '?')}" + (f" scripts={','.join(scripts)}" if scripts else ""))
                    if deps:
                        lines.append("  deps: " + more(sorted(set(deps)), 30))
                else:
                    pk = data.get("package", {})
                    deps = sorted((data.get("dependencies") or {}).keys())
                    lines.append(f"{rel}: crate={pk.get('name', '?')}")
                    if deps:
                        lines.append("  deps: " + more(deps, 30))
            else:
                nm = re.search(r"^name\s*=\s*\"([^\"]+)\"", text, re.M)
                lines.append(f"{rel}: name={nm.group(1) if nm else '?'}")
        elif base.startswith("requirements") and base.endswith(".txt"):
            pk = []
            for ln in read_small(root, rel).splitlines():
                ln = ln.split("#")[0].strip()
                if ln and not ln.startswith("-"):
                    pk.append(re.split(r"[<>=!~\[; @]", ln, 1)[0])
            if pk:
                lines.append(f"{rel}: " + more(sorted(set(pk)), 30))
        elif base == "go.mod":
            text = read_small(root, rel)
            mm = re.search(r"^\s*module\s+(\S+)", text, re.M)
            req = re.findall(r"^\s*(?:require\s+)?([\w.\-/]+\.[\w.\-/]+)\s+v[\w.\-+]+", text, re.M)
            lines.append(f"{rel}: module={mm.group(1) if mm else '?'}")
            if req:
                lines.append("  deps: " + more(sorted(set(req)), 20))
        elif base == "CMakeLists.txt":
            text = read_small(root, rel)
            pn = re.search(r"(?i)^\s*project\s*\(\s*([\w\-.]+)", text, re.M)
            tg = re.findall(r"(?i)\b(?:add_library|add_executable|pybind11_add_module)\s*\(\s*([\w\-.]+)", text)
            lines.append(f"{rel}: project={pn.group(1) if pn else '?'}" + (f" targets={','.join(tg)}" if tg else ""))
        elif base in ("pom.xml", "build.gradle", "build.gradle.kts", "settings.gradle", "Makefile", "Dockerfile",
                      "setup.py", "setup.cfg", "tsconfig.json", "AndroidManifest.xml", "docker-compose.yml") or base.endswith((".csproj", ".sln", ".vcxproj")):
            other_build.append(rel)
    if other_build:
        lines.append("other build/config files: " + more(other_build, 16))
    return lines


# =============================================================================
# rendering
# =============================================================================

LEGEND = """\
HOW TO READ THIS DIGEST  (generated by distill.py v{ver}; deterministic static analysis, no AI summarisation)
 * The FEATURE CATALOG comes first: what the software is for and what it can do. LAYER 0 = project map.
   LAYER 1 = one skeleton per module, most depended-on first. LAYER 2 = the real source of the most important functions.
 * A skeleton is real code in that file's own language with every function body removed. The trailing comment holds facts:
     L10-20    line range of the removed body in the original file (request that range when you must edit/read it)
     "text"    first line of the doc comment
     calls:    internal calls, resolved statically, as <module>:<Qualified.name>   ('~' = guessed from a unique method name,
               'ffi>' = call into native code in another language)
     uses:     third-party APIs called        raises: exceptions raised       writes: instance attributes assigned
     touches:  side-effect tags (heuristic): fs net proc db env io time rand thread ffi dyn
     attrs:    instance state set in __init__ ;  inner: nested helper functions ;  async / generator
 * Facts are static: dynamic dispatch, reflection, eval/getattr, dependency injection and runtime-built names are NOT followed
   (such functions carry 'dyn'). Anything not parsed is listed under WARNINGS, never silently dropped.
"""


def short_names(paths: List[str]) -> Dict[str, str]:
    by_base: Dict[str, List[str]] = defaultdict(list)
    for p in paths:
        by_base[p.rsplit("/", 1)[-1]].append(p)
    out: Dict[str, str] = {}
    for p in paths:
        parts = p.split("/")
        group = by_base[parts[-1]]
        for k in range(1, len(parts) + 1):
            cand = "/".join(parts[-k:])
            if sum(1 for q in group if q == cand or q.endswith("/" + cand)) == 1:
                out[p] = cand
                break
        else:
            out[p] = p
    return out


def cm_leader(lang: str) -> str:
    return COMMENT_LEADER.get(lang, "//")


def is_private(s: Sym, lang: str) -> bool:
    n = re.split(r"::|\.", s.name)[-1]
    if lang == "python":
        return n.startswith("_") and not (n.startswith("__") and n.endswith("__"))
    if lang in ("javascript", "typescript", "tsx"):
        return n.startswith("_") or n.startswith("#") or bool(re.match(r"^(?:(?:public|static|readonly|abstract|override|async)\s+)*(?:private|protected)\b", s.sig))
    if lang == "go":
        return n[:1].islower()
    if lang == "rust":
        return not s.sig.lstrip().startswith("pub")
    if lang in ("java", "c_sharp", "kotlin", "scala"):
        return bool(re.search(r"\bprivate\b", s.sig.split("(")[0]))
    if lang in ("c", "cpp"):
        return s.access == "private" or (lang == "c" and bool(re.search(r"\bstatic\b", s.sig.split("(")[0])))
    return False


def sym_class(s: Sym) -> str:
    if s.kind in CONTAINER_KINDS:
        return "type"
    if s.kind in ("func", "method"):
        return "fn"
    return "var"


def sym_signature(mod: Module) -> Counter:
    return Counter((q, sym_class(s)) for q, s in walk_syms(mod.syms))


# =============================================================================
# size limit helpers: smart pruning so the digest never exceeds the byte cap
# =============================================================================

def sz(s: str) -> int:
    return len(s.encode("utf-8"))


def fit_lines(lines: List[str], max_bytes: int, what: str = "lines") -> List[str]:
    """Keep leading lines while they fit in max_bytes; callers sort lines most-important-first."""
    if sum(sz(x) + 1 for x in lines) <= max_bytes:
        return lines
    out: List[str] = []
    used = 0
    reserve = 60
    for i, ln in enumerate(lines):
        b = sz(ln) + 1
        if used + b > max_bytes - reserve:
            out.append(f"... +{len(lines) - i} more {what} omitted (size limit)")
            return out
        out.append(ln)
        used += b
    return out


_KIND_BASE = {"class": 3.0, "struct": 3.0, "interface": 3.0, "trait": 3.0, "object": 3.0, "enum": 2.0, "func": 2.0,
              "method": 1.5, "export": 2.0, "namespace": 1.0, "impl": 1.0, "type": 1.0, "macro": 0.6,
              "const": 0.8, "var": 0.3, "field": 0.2}


def sym_importance(mod: Module, q: str, s: Sym, indeg: Dict[Tuple[str, str], float]) -> float:
    sc = _KIND_BASE.get(s.kind, 0.5)
    sc += 2.5 * indeg.get((mod.path, q), 0.0)
    if not is_private(s, mod.lang):
        sc += 1.0
    if s.name in ("main", "Main"):
        sc += 4.0
    if s.doc:
        sc += 0.5
    sc += min(2.0, max(0, s.end - s.line) / 60.0)
    return sc


def prune_syms(mod: Module, cap: int, indeg: Dict[Tuple[str, str], float]) -> Tuple[List[Sym], int]:
    """Keep the `cap` most important symbols (plus their containers), original order preserved."""
    items: List[Tuple[str, Sym, int]] = []

    def rec(syms: List[Sym], prefix: str, parent: int):
        for s in syms:
            q = f"{prefix}.{s.name}" if prefix else s.name
            i = len(items)
            items.append((q, s, parent))
            rec(s.children, q, i)

    rec(mod.syms, "", -1)
    pos = {id(s): i for i, (_, s, _) in enumerate(items)}
    ranked = sorted(range(len(items)), key=lambda i: (-round(sym_importance(mod, items[i][0], items[i][1], indeg), 6), i))
    keep: Set[int] = set()
    for i in ranked[:cap]:
        j = i
        while j >= 0 and j not in keep:
            keep.add(j)
            j = items[j][2]

    def build(syms: List[Sym]) -> List[Sym]:
        return [replace(s, children=build(s.children)) for s in syms if pos[id(s)] in keep]

    return build(mod.syms), len(items) - len(keep)


class Renderer:
    def __init__(self, mods: Dict[str, Module], order: List[str], rank: Dict[str, float], links: List[Link],
                 raw_calls: bool = False):
        self.mods, self.order, self.rank = mods, order, rank
        self.sn_map = short_names(sorted(mods))
        self.raw_calls = raw_calls
        self.pos = {p: i + 1 for i, p in enumerate(order)}
        self.used_by: Dict[str, List[str]] = defaultdict(list)
        for p, m in mods.items():
            for d in m.deps:
                self.used_by[d].append(p)
        self.out_links: Dict[str, List[Link]] = defaultdict(list)
        self.in_links: Dict[str, List[Link]] = defaultdict(list)
        for l in links:
            self.out_links[l.src].append(l)
            self.in_links[l.dst].append(l)
        self._cache: Dict[Tuple[str, int], Tuple[List[str], List[str]]] = {}
        self._ccache: Dict[Tuple[str, int, int], str] = {}
        self.indeg: Dict[Tuple[str, str], float] = defaultdict(float)     # how often a symbol is called by others
        for p in sorted(mods):
            for q, s in walk_syms(mods[p].syms):
                for x in s.links:
                    t = x[1:] if x.startswith("~") else x
                    if t.startswith("ffi:"):
                        fp, _, fn = t[4:].rpartition(":")
                        self.indeg[(fp, fn)] += 1.0
                    else:
                        fp, _, qq = t.partition(":")
                        self.indeg[(fp, qq)] += 1.0
                        if "." in qq:
                            self.indeg[(fp, qq.rsplit(".", 1)[0])] += 0.5

    def sn(self, p: str) -> str:
        return self.sn_map.get(p, p)

    def fmt_link(self, x: str) -> str:
        pre = ""
        if x.startswith("~"):
            pre, x = "~", x[1:]
        if x.startswith("ffi:"):
            path, _, name = x[4:].rpartition(":")
            return f"ffi>{self.sn(path)}:{name}"
        path, _, q = x.partition(":")
        return f"{pre}{self.sn(path)}:{q}"

    # -- facts ---------------------------------------------------------------
    def facts(self, s: Sym, level: int) -> str:
        p = [f"L{s.line}" if s.end <= s.line else f"L{s.line}-{s.end}"]
        if level >= 2 and s.doc:
            p.append('"' + s.doc.replace('"', "'") + '"')
        if level >= 2 and s.links:
            p.append("calls: " + more([self.fmt_link(x) for x in s.links], 10))
        if level >= 3 and s.ext_uses:
            p.append("uses: " + more(s.ext_uses, 8))
        if level >= 3 and self.raw_calls and s.calls:
            p.append("raw: " + more(s.calls, 15))
        if level >= 2 and s.value and s.kind in ("func", "method"):
            p.append("expr: " + s.value)
        if level >= 2 and s.effects:
            p.append("touches: " + ",".join(s.effects))
        if level >= 2 and s.raises:
            p.append("raises: " + more(s.raises, 6))
        if level >= 3 and s.writes:
            p.append("writes: " + more(["self." + w for w in s.writes], 8))
        for n in s.notes:
            if level >= 3 or n.startswith(("attrs", "generator", "global-write", "async")):
                p.append(n)
        return " | ".join(p)

    # -- python skeleton -----------------------------------------------------
    def py_syms(self, syms: List[Sym], depth: int, level: int, out: List[str], lang: str):
        ind = "    " * depth
        hidden = 0
        for s in syms:
            if level <= 1 and is_private(s, lang):
                hidden += 1
                continue
            for d in s.decos:
                out.append(f"{ind}@{d}")
            fc = self.facts(s, level) if level >= 1 else ""
            if s.kind == "class":
                out.append(f"{ind}{s.sig}:  # {fc}")
                before = len(out)
                self.py_syms(s.children, depth + 1, level, out, lang)
                if len(out) == before:
                    out.append(f"{ind}    ...")
            elif s.kind in ("func", "method"):
                out.append(f"{ind}{s.sig}: ...  # {fc}")
            else:
                out.append(f"{ind}{s.sig}" + (f"  # L{s.line}" if level >= 3 else ""))
        if hidden:
            out.append(f"{ind}# +{hidden} private")

    # -- c-like skeleton (tree-sitter languages and regex mode) ---------------
    def c_syms(self, syms: List[Sym], depth: int, level: int, out: List[str], lang: str, parent_kind: str = ""):
        ind = "  " * depth
        cm = cm_leader(lang)
        hidden = 0
        acc = ""
        for s in syms:
            if level <= 1 and is_private(s, lang):
                hidden += 1
                continue
            if lang == "cpp" and level >= 2 and parent_kind in ("class", "struct") and s.access and s.access != acc:
                out.append(f"{ind[:-2] if depth else ''}{s.access}:")
                acc = s.access
            fc = self.facts(s, level) if level >= 1 else ""
            tail = f"  {cm} {fc}" if fc else ""
            if s.kind in CONTAINER_KINDS:
                if s.children or s.has_body:
                    semi = ";" if (lang in ("c", "cpp") and s.kind in ("class", "struct", "enum")) else ""
                    members = f" {s.value} " if (s.kind == "enum" and s.value) else ""
                    if members and not s.children:
                        out.append(f"{ind}{s.sig} {{{members}}}{semi}{tail}")
                        continue
                    if members:
                        out.append(f"{ind}{s.sig} {{{members};{tail}")
                        self.c_syms(s.children, depth + 1, level, out, lang, s.kind)
                        out.append(f"{ind}}}{semi}")
                        continue
                    out.append(f"{ind}{s.sig} {{{tail}")
                    self.c_syms(s.children, depth + 1, level, out, lang, s.kind)
                    out.append(f"{ind}}}{semi}")
                else:
                    out.append(f"{ind}{s.sig}{tail}")
            elif s.kind in ("func", "method"):
                out.append(f"{ind}{s.sig} {{}}{tail}" if s.has_body else f"{ind}{s.sig}{tail}")
            else:
                comma = "," if (lang == "rust" and s.kind == "field") else ""
                out.append(f"{ind}{s.sig}{comma}" + (f"  {cm} L{s.line}" if level >= 3 else ""))
        if hidden:
            out.append(f"{ind}{cm} +{hidden} private")

    def imports_lines(self, mod: Module) -> List[str]:
        out: List[str] = []
        if mod.lang != "python":
            return [i.text or i.spec for i in mod.imports]
        groups: List[List] = []      # [kind, level, spec, typing, names]
        for i in mod.imports:
            if i.spec == "__future__":
                continue
            if i.kind == "from" and not i.star:
                for g in groups:
                    if g[0] == "from" and g[1] == i.level and g[2] == i.spec and g[3] == i.typing_only:
                        g[4].extend(n for n in i.names if n not in g[4])
                        break
                else:
                    groups.append(["from", i.level, i.spec, i.typing_only, list(i.names)])
            elif i.kind == "import" and groups and groups[-1][0] == "import" and groups[-1][3] == i.typing_only:
                groups[-1][4].extend(n for n in i.names if n not in groups[-1][4])
            elif i.kind == "import":
                groups.append(["import", 0, "", i.typing_only, list(i.names)])
            else:
                groups.append(["raw", 0, i.text, i.typing_only, []])
        for kind, level, spec, typing, names in groups:
            if kind == "from":
                line = f"from {'.' * level}{spec} import {', '.join(names)}"
            elif kind == "import":
                line = "import " + ", ".join(names)
            else:
                line = spec
            out.append(line + ("  # typing-only" if typing else ""))
        return out

    def body(self, mod: Module, level: int) -> List[str]:
        out: List[str] = []
        cm = cm_leader(mod.lang)
        if level >= 3:
            if mod.lang == "python" and mod.doc:
                out.append(f'"""{mod.doc.replace(chr(34), chr(39))}"""')
            out += self.imports_lines(mod)
            if mod.stmts:
                cmx = cm_leader(mod.lang)
                for ln, tx in mod.stmts[:12]:
                    out.append(f"{cmx} L{ln} runs at import: {tx}")
                if len(mod.stmts) > 12:
                    out.append(f"{cmx} +{len(mod.stmts) - 12} more top-level statements")
        if level == 0:
            names = []
            for s in mod.syms:
                if s.kind in CONTAINER_KINDS and s.children:
                    kids = [c.name for c in s.children if not is_private(c, mod.lang)]
                    names.append(s.name + ("{" + more(kids, 6) + "}" if kids else ""))
                elif not is_private(s, mod.lang):
                    names.append(s.name)
            return [f"{cm} symbols: " + more(names, 40)]
        if mod.lang == "python":
            self.py_syms(mod.syms, 0, level, out, mod.lang)
        else:
            self.c_syms(mod.syms, 0, level, out, mod.lang)
        return out

    def header(self, mod: Module, level: int) -> List[str]:
        p = mod.path
        h = [f"=== {p} [{mod.lang} | {mod.lines} lines | rank #{self.pos.get(p, 0)}/{len(self.order)}"
             f"{' | ' + mod.mode + '-parse' if mod.mode != 'ast' and mod.mode != 'ts' else ''}] ==="]
        if level == 0:
            if mod.doc:
                h.append(f'  purpose: "{mod.doc}"')
            return h
        if mod.doc:
            h.append(f'  purpose: "{mod.doc}"')
        deps = [self.sn(d) for d in sorted(mod.deps)]
        if deps:
            h.append("  imports: " + more(deps, 14))
        if mod.externals and level >= 2:
            h.append("  ext: " + more([f"{k}" for k, _ in sorted(mod.externals.items(), key=lambda kv: (-kv[1], kv[0]))], 10))
        ub = [self.sn(u) for u in sorted(self.used_by.get(p, []))]
        if ub:
            h.append(f"  used-by ({len(ub)}): " + more(ub, 10))
        ol = sorted({(l.kind, self.sn(l.dst) if l.dst in self.mods else l.dst) for l in self.out_links.get(p, []) if l.kind != "ffi-call"})
        il = sorted({(l.kind, self.sn(l.src)) for l in self.in_links.get(p, []) if l.kind != "ffi-call"})
        if ol or il:
            segs = [f"-> {k}: {v}" for k, v in ol[:8]] + [f"<- {k}: {v}" for k, v in il[:8]]
            h.append("  links: " + "; ".join(segs))
        if mod.entry:
            h.append("  entry: " + "; ".join(mod.entry))
        if level >= 2 and mod.top_calls:
            h.append("  runs-at-import: " + more(uniq_sorted(mod.top_calls), 6))
        warn = list(mod.notes)
        dyn = [q for q, s in walk_syms(mod.syms) if "dyn" in s.effects]
        if dyn:
            warn.append("dynamic features in: " + more(dyn, 5))
        if mod.unrec:
            warn.append("unmodelled top-level: " + ", ".join(f"{k}({v})" for k, v in sorted(mod.unrec.items())[:6]))
        if warn and level >= 2:
            h.append("  warnings: " + "; ".join(warn))
        return h

    def render(self, mod: Module, level: int) -> Tuple[List[str], List[str]]:
        key = (mod.path, level)
        if key not in self._cache:
            self._cache[key] = (self.header(mod, level), self.body(mod, level))
        return self._cache[key]

    def module_text(self, mod: Module, level: int) -> str:
        h, b = self.render(mod, level)
        return "\n".join(h + b) + "\n"

    def module_text_capped(self, mod: Module, level: int, cap: int) -> str:
        """Like module_text, but keeps only the `cap` most important symbols (cap 0 = all)."""
        if not cap or level == 0 or cap >= count_syms(mod):
            return self.module_text(mod, level)
        key = (mod.path, level, cap)
        if key not in self._ccache:
            pruned, omitted = prune_syms(mod, cap, self.indeg)
            h = self.header(mod, level)
            b = self.body(replace(mod, syms=pruned), level)
            b.append(f"{cm_leader(mod.lang)} +{omitted} less important symbols omitted (size limit)")
            self._ccache[key] = "\n".join(h + b) + "\n"
        return self._ccache[key]


def render_tree(dirs: Dict[str, int], mods: Dict[str, Module], cap: int = 90) -> List[str]:
    nodes: Dict[str, Dict] = {"": {"kids": set(), "files": 0, "lines": 0, "langs": Counter()}}

    def ensure(path: str):
        if path in nodes:
            return
        nodes[path] = {"kids": set(), "files": 0, "lines": 0, "langs": Counter()}
        parent = dirname(path)
        ensure(parent)
        nodes[parent]["kids"].add(path)

    for d in dirs:
        ensure(d)
    direct_src: Dict[str, int] = Counter()
    for p, m in mods.items():
        d = dirname(p)
        ensure(d)
        direct_src[d] += 1
        a = d
        while True:
            nodes[a]["files"] += 1
            nodes[a]["lines"] += m.lines
            nodes[a]["langs"][m.lang] += 1
            if not a:
                break
            a = dirname(a)
    lines: List[str] = []
    budget = [cap]

    def fmt(path: str, label: str) -> str:
        n = nodes[path]
        langs = ", ".join(f"{k}({v})" for k, v in sorted(n["langs"].items(), key=lambda kv: (-kv[1], kv[0]))[:4])
        return f"{label}  ({n['files']} src files, {n['lines']} lines{'; ' + langs if langs else ''})"

    def walk(path: str, depth: int, label: str):
        if budget[0] <= 0:
            return
        # collapse single-child chains that hold no source files themselves
        while path and direct_src.get(path, 0) == 0 and sum(1 for k in nodes[path]["kids"] if nodes[k]["files"] > 0) == 1:
            kid = next(k for k in sorted(nodes[path]["kids"]) if nodes[k]["files"] > 0)
            label = label + "/" + kid.rsplit("/", 1)[-1]
            path = kid
        budget[0] -= 1
        lines.append("  " * depth + fmt(path, label + "/" if path else "./"))
        kids = sorted(k for k in nodes[path]["kids"] if nodes[k]["files"] > 0)
        if depth >= 6 and kids:
            lines.append("  " * (depth + 1) + f"... {len(kids)} deeper directories")
            return
        for k in kids:
            if budget[0] <= 0:
                lines.append("  " * (depth + 1) + f"... {len(kids)} subdirectories (truncated)")
                break
            walk(k, depth + 1, k.rsplit("/", 1)[-1])

    walk("", 0, "")
    return lines


@dataclass
class Result:
    text: str
    stats: Dict[str, object]
    ok: bool
    problems: List[str]


def render_links(links: List[Link], mods: Dict[str, Module], rd: "Renderer") -> List[str]:
    if not links:
        return ["(none detected)"]
    caps = {"native-lib": 40, "ffi-call": 40, "subprocess": 30, "http": 30, "shared-name": 30, "file": 30}
    out: List[str] = []
    by_kind: Dict[str, List[Link]] = defaultdict(list)
    for l in links:
        by_kind[l.kind].append(l)
    for kind in ("native-lib", "ffi-call", "subprocess", "http", "shared-name", "file"):
        ls = by_kind.get(kind)
        if not ls:
            continue
        if kind == "file":
            ls = [l for l in ls if not (l.dst in mods and lang_group(mods[l.dst].lang) == lang_group(mods[l.src].lang))]
        lines: List[Tuple[int, str, str]] = []
        if kind == "ffi-call":
            for l in ls:
                lines.append((0, rd.sn(l.src), f"ffi-call: {rd.sn(l.src)}:{l.src_sym} -> {rd.sn(l.dst)}:{l.dst_sym}"))
        else:
            grp: Dict[Tuple[str, str], List[Link]] = defaultdict(list)
            for l in ls:
                key = (l.src, l.evidence if kind in ("native-lib", "subprocess", "shared-name") else "")
                grp[key].append(l)
            for (src, ev), g in grp.items():
                dsts = sorted({(rd.sn(l.dst) if l.dst in mods else l.dst) for l in g})
                arrow = "<->" if kind == "shared-name" else "->"
                evs = ev or (g[0].evidence if len(dsts) == 1 else "")
                cross = 0 if any(l.dst in mods and lang_group(mods[l.dst].lang) != lang_group(mods[l.src].lang) or l.dst not in mods for l in g) else 1
                lines.append((cross, rd.sn(src), f"{kind}: {rd.sn(src)} {arrow} {more(dsts, 4)}" + (f"  ({evs})" if evs else "")))
        lines.sort()
        cap = caps[kind]
        out += [t for _, _, t in lines[:cap]]
        if len(lines) > cap:
            out.append(f"... {len(lines) - cap} more {kind} links (cross-language ones are listed first)")
    return out or ["(none detected)"]


def count_syms(mod: Module) -> int:
    return sum(1 for _ in walk_syms(mod.syms))


def verify_modules(mods: Dict[str, Module], rd: Renderer, use_ts: bool,
                   tick: Optional[Callable[[str], None]] = None) -> Tuple[Dict[str, object], List[str]]:
    checked = ok = na = 0
    extracted = recovered = 0
    problems: List[str] = []
    na_reasons: Counter = Counter()
    for p in sorted(mods):
        m = mods[p]
        if tick:
            tick(p)
        n = count_syms(m)
        extracted += n
        if m.mode == "regex" or m.partial:
            na += 1
            recovered += n
            na_reasons["regex-parse" if m.mode == "regex" else "grammar-errors"] += 1
            continue
        body = "\n".join(rd.render(m, 3)[1]) + "\n"
        try:
            if m.lang == "python":
                again = PyExtractor(body, "x.py").run()
            else:
                parser = get_ts_parser(m.lang)
                if parser is None:
                    na += 1
                    recovered += n
                    na_reasons["no-grammar"] += 1
                    continue
                again = TSExtractor(parser, m.lang, body.encode("utf-8"), "x").run()
        except Exception as e:
            checked += 1
            problems.append(f"{p}: skeleton failed to re-parse ({type(e).__name__}: {clip(str(e), 60)})")
            continue
        checked += 1
        a, b = sym_signature(m), sym_signature(again)
        recovered += sum(b.values()) if a != b else n
        if a == b:
            ok += 1
        else:
            miss = sorted((a - b).keys())[:3]
            extra = sorted((b - a).keys())[:3]
            problems.append(f"{p}: skeleton mismatch missing={[q for q, _ in miss]} extra={[q for q, _ in extra]}")
    return {"checked": checked, "ok": ok, "n/a": na, "na_reasons": dict(na_reasons),
            "extracted": extracted, "recovered": recovered}, problems


@dataclass
class Options:
    root: str
    budget: int = 0
    map_only: bool = False
    extra_ignore: List[str] = field(default_factory=list)
    default_ignore: bool = True
    gitignore: bool = True
    hidden: bool = False
    max_bytes: int = 2_000_000
    follow_links: bool = False
    use_ts: bool = True
    raw_calls: bool = False
    verify: bool = True
    max_out: int = 150_000          # hard cap on digest size in bytes (0 = unlimited)
    jobs: int = 0                   # parser threads (0 = auto, 1 = serial); output is identical either way
    only: Optional[Set[str]] = None # files ticked in the picker (None = the whole folder)


# =============================================================================
# feature catalog: what the software is FOR and what it can DO (page one of the digest)
# =============================================================================

CAT_SHARE = 0.08                 # share of the size limit given to the catalog
CAT_CAP_UNLIMITED = 16_000       # catalog size when there is no size limit
BODY_SHARE = 0.32                # share of the size limit reserved for real function bodies (unused share flows back)
BODY_FN_LINES = 55               # one function body is cut after this many lines
BODY_MOD_FRAC = 0.25             # no single module may take more than this share of the bodies budget
BODY_MIN_SPAN = 4                # functions shorter than this are trivial: the skeleton already says everything
BODY_EST_LINE = 40               # estimated bytes per body line (used only to plan; the real size is measured)

README_NAMES = {"readme", "readme.md", "readme.rst", "readme.txt", "readme.markdown"}
README_SKIP_HEAD = re.compile(r"licen[cs]e|contribut|changelog|credits?|acknowledg|table of contents|^contents$|badges?|"
                              r"sponsor|authors?|code of conduct|donat|star history|^links?$", re.I)
README_FEAT_HEAD = re.compile(r"feature|capabilit|what (?:it|this)|highlights?|overview|about|usage|supports?|functions?|"
                              r"why|how it works", re.I)
ANDROID_PERM = {
    "CAMERA": "camera", "RECORD_AUDIO": "microphone", "ACCESS_FINE_LOCATION": "gps", "ACCESS_COARSE_LOCATION": "location",
    "ACCESS_BACKGROUND_LOCATION": "background location", "INTERNET": "internet", "READ_EXTERNAL_STORAGE": "storage read",
    "WRITE_EXTERNAL_STORAGE": "storage write", "MANAGE_EXTERNAL_STORAGE": "all-files storage", "READ_MEDIA_IMAGES": "photos",
    "READ_MEDIA_VIDEO": "videos", "READ_MEDIA_AUDIO": "audio files", "SYSTEM_ALERT_WINDOW": "overlay window",
    "ACTIVITY_RECOGNITION": "pedometer/steps", "BODY_SENSORS": "body sensors", "BLUETOOTH": "bluetooth",
    "BLUETOOTH_CONNECT": "bluetooth", "BLUETOOTH_SCAN": "bluetooth", "NFC": "nfc", "VIBRATE": "vibration",
    "FOREGROUND_SERVICE": "foreground service", "POST_NOTIFICATIONS": "notifications", "READ_CONTACTS": "contacts",
    "CALL_PHONE": "phone calls", "SEND_SMS": "sms send", "READ_SMS": "sms read", "USE_BIOMETRIC": "biometrics",
    "USE_FINGERPRINT": "fingerprint", "WAKE_LOCK": "keep awake", "RECEIVE_BOOT_COMPLETED": "autostart",
    "BIND_ACCESSIBILITY_SERVICE": "accessibility service", "REQUEST_INSTALL_PACKAGES": "install apps",
    "QUERY_ALL_PACKAGES": "list installed apps", "MODIFY_AUDIO_SETTINGS": "audio settings",
    "CHANGE_WIFI_STATE": "wifi control", "ACCESS_WIFI_STATE": "wifi state", "ACCESS_NETWORK_STATE": "network state",
}
AREA_GENERIC = {"src", "app", "lib", "source", "sources", "main", "java", "kotlin", "com", "org", "packages", "internal",
                "pkg", "cmd", "apps"}


def clean_md(s: str) -> str:
    s = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", s)
    s = s.replace("`", "").replace("**", "").replace("*", "")
    return collapse(s.strip("_ "))


def more_s(items: List[str], n: int) -> str:
    return "; ".join(items) if len(items) <= n else "; ".join(items[:n]) + f"; +{len(items) - n} more"


def readme_facts(text: str, rst: bool) -> Tuple[str, str, List[str], List[str]]:
    """(title, one-paragraph summary, feature bullets, section headings) of a README, found by plain text rules."""
    lines = text.replace("\r\n", "\n").lstrip("\ufeff").split("\n")
    title, summary, heads, feats = "", "", [], []
    para: List[str] = []
    in_fence = seen_summary = cur_feat = False
    for i, raw in enumerate(lines):
        s = raw.strip()
        if s.startswith("```") or s.startswith("~~~"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        head: Optional[str] = None
        m = re.match(r"^#{1,3}\s+(.+?)\s*#*$", s)
        if m:
            head = m.group(1)
        elif rst and s and i + 1 < len(lines) and re.fullmatch(r"([=\-~^\"])\1{2,}", lines[i + 1].strip()):
            head = s
        if head is not None:
            head = clean_md(head)
            if para and not seen_summary:
                summary, seen_summary = " ".join(para), True
            para = []
            if head:
                if not title:
                    title = head
                elif not README_SKIP_HEAD.search(head):
                    heads.append(head)
                cur_feat = bool(README_FEAT_HEAD.search(head))
            continue
        if not s:
            if para and not seen_summary:
                summary, seen_summary = " ".join(para), True
            para = []
            continue
        if s.startswith(("[![", "![", "<img", "<p", "</p", "<div", "</div", "<a ", "<br", "<h", "<!--", "|", ">", "---", "===")):
            continue
        if re.match(r"^(?:[-*+]|\d+\.)\s+", s):
            if cur_feat and len(feats) < 14:
                feats.append(clip(clean_md(re.sub(r"^(?:[-*+]|\d+\.)\s+", "", s)), 100))
            continue
        if not seen_summary:
            para.append(s)
    if para and not seen_summary:
        summary = " ".join(para)
    return clip(title, 80), clip(clean_md(summary), 320), feats, heads[:24]


def android_label(root: str, all_files: Dict[str, int], raw: str) -> str:
    if raw.startswith("@string/"):
        key = raw[len("@string/"):]
        for rel in sorted(all_files):
            if rel.lower().endswith("/values/strings.xml") or rel.lower() == "values/strings.xml":
                m = re.search(r'<string\s+name="' + re.escape(key) + r'"[^>]*>([^<]+)</string>', read_small(root, rel, 120_000))
                if m:
                    return collapse(m.group(1))
    return raw


def manifest_purpose(root: str, all_files: Dict[str, int]) -> List[str]:
    out: List[str] = []
    for rel in sorted((r for r in all_files if r.count("/") <= 4), key=lambda r: (r.count("/"), r)):
        if len(out) >= 8:
            break
        base = rel.rsplit("/", 1)[-1]
        if base in ("package.json", "composer.json", "manifest.json"):
            try:
                j = json.loads(read_small(root, rel))
            except ValueError:
                continue
            if not isinstance(j, dict) or (base == "manifest.json" and "manifest_version" not in j):
                continue
            d = j.get("description")
            kw = j.get("keywords")
            if isinstance(d, str) and d.strip():
                out.append(f"{rel}: {clip(d, 160)}" + (f" (keywords: {', '.join(str(k) for k in kw[:8])})" if isinstance(kw, list) and kw else ""))
        elif base in ("pyproject.toml", "Cargo.toml"):
            m = re.search(r"(?m)^description\s*=\s*[\"']([^\"'\n]+)[\"']", read_small(root, rel))
            if m:
                out.append(f"{rel}: {clip(m.group(1), 160)}")
        elif base == "setup.py":
            m = re.search(r"description\s*=\s*['\"]([^'\"\n]+)['\"]", read_small(root, rel))
            if m:
                out.append(f"{rel}: {clip(m.group(1), 160)}")
        elif base == "pubspec.yaml":
            m = re.search(r"(?m)^description:\s*(.+)$", read_small(root, rel))
            if m:
                out.append(f"{rel}: {clip(m.group(1).strip(chr(34) + chr(39) + ' '), 160)}")
        elif base == "pom.xml" or base.endswith(".csproj"):
            m = re.search(r"<[Dd]escription>([^<]+)</[Dd]escription>", read_small(root, rel))
            if m:
                out.append(f"{rel}: {clip(m.group(1), 160)}")
        elif base == "AndroidManifest.xml":
            m = re.search(r'<application\b[^>]*?android:label="([^"]+)"', read_small(root, rel, 120_000))
            if m:
                out.append(f"{rel}: android app \"{android_label(root, all_files, m.group(1))}\"")
        elif base == "Info.plist":
            m = re.search(r"<key>CFBundleDisplayName</key>\s*<string>([^<]+)</string>", read_small(root, rel, 120_000))
            if m:
                out.append(f"{rel}: ios app \"{collapse(m.group(1))}\"")
    return out


def permission_lines(root: str, all_files: Dict[str, int]) -> List[str]:
    out: List[str] = []
    mf = sorted((r for r in all_files if r.rsplit("/", 1)[-1] == "AndroidManifest.xml"), key=lambda r: (r.count("/"), r))[:4]
    for rel in mf:
        t = read_small(root, rel, 200_000)
        perms = sorted({p.rsplit(".", 1)[-1] for p in re.findall(r'<uses-permission[^>]*?android:name="([^"]+)"', t)})
        if perms:
            out.append(f"android permissions ({rel}): " + ", ".join(f"{p}={ANDROID_PERM[p]}" if p in ANDROID_PERM else p for p in perms))
        feats = sorted({f.rsplit(".", 1)[-1] for f in re.findall(r'<uses-feature[^>]*?android:name="([^"]+)"', t)})
        if feats:
            out.append(f"android hardware features ({rel}): " + ", ".join(feats))
        for tag, label in (("activity", "screens/activities"), ("service", "services"), ("receiver", "receivers")):
            names = sorted({n.rsplit(".", 1)[-1] for n in re.findall(r"<" + tag + r'\b[^>]*?android:name="([^"]+)"', t)})
            if names:
                out.append(f"android {label}: " + more(names, 12))
    for rel in sorted((r for r in all_files if r.rsplit("/", 1)[-1] == "Info.plist"), key=lambda r: (r.count("/"), r))[:3]:
        t = read_small(root, rel, 200_000)
        items = [f"{k}=\"{clip(v, 70)}\"" for k, v in re.findall(r"<key>NS(\w+?)UsageDescription</key>\s*<string>([^<]*)</string>", t)]
        if items:
            out.append(f"ios permissions ({rel}): " + more_s(items, 10))
        m = re.search(r"<key>UIBackgroundModes</key>\s*<array>(.*?)</array>", t, re.S)
        if m:
            out.append("ios background modes: " + ", ".join(re.findall(r"<string>([^<]+)</string>", m.group(1))))
    for rel in sorted((r for r in all_files if r.rsplit("/", 1)[-1] == "manifest.json" and r.count("/") <= 3)):
        try:
            j = json.loads(read_small(root, rel))
        except ValueError:
            continue
        if isinstance(j, dict) and "manifest_version" in j:
            ps = [str(x) for x in (j.get("permissions") or []) if isinstance(x, str)]
            if ps:
                out.append(f"browser-extension permissions ({rel}): " + more(sorted(ps), 14))
    return out


def resource_strings(root: str, all_files: Dict[str, int]) -> List[str]:
    """Curated UI text kept by developers in resource files (Android strings.xml, iOS .strings, i18n json/arb), default locale only."""
    cand: List[Tuple[str, str]] = []
    for rel in sorted(all_files, key=lambda r: (r.count("/"), r)):
        low = rel.lower()
        base = low.rsplit("/", 1)[-1]
        if base == "strings.xml" and re.search(r"(?:^|/)values(?:/|$)", low):
            cand.append(("x", rel))
        elif base.endswith(".strings") and ("/en.lproj/" in low or "/base.lproj/" in low):
            cand.append(("s", rel))
        elif re.fullmatch(r"(?:[\w-]*[_-])?en(?:[_-][a-z]{2,4})?\.(?:json|arb)", base) and (
                base.endswith(".arb") or re.search(r"(?:^|/)(?:locales?|i18n|l10n|lang|languages|translations?|messages|strings|intl)(?:/|$)", low)):
            cand.append(("j", rel))
    out: List[str] = []
    for kind, rel in cand[:6]:
        t = read_small(root, rel, 200_000)
        vals: List[str] = []
        if kind == "x":
            for attrs, v in re.findall(r"<string\s+([^>]*)>([^<]+)</string>", t):
                if 'translatable="false"' not in attrs:
                    vals.append(v)
        elif kind == "s":
            vals = re.findall(r'"[^"\n]+"\s*=\s*"([^"\n]+)"\s*;', t)
        else:
            try:
                j = json.loads(t)
            except ValueError:
                continue
            stack = [j]
            while stack and len(vals) < 400:
                x = stack.pop()
                if isinstance(x, dict):
                    stack.extend(v for k, v in reversed(list(x.items())) if not str(k).startswith("@"))
                elif isinstance(x, list):
                    stack.extend(reversed(x))
                elif isinstance(x, str):
                    vals.append(x)
        labs: List[str] = []
        for v in vals:
            v = collapse(v.replace("\\'", "'"))
            if v not in labs and ui_ok(v):
                labs.append(v)
            if len(labs) >= 80:
                break
        for i in range(0, len(labs), 14):
            out.append(f"{rel}: " + " | ".join(f'"{x}"' for x in labs[i:i + 14]))
    return out


def area_of(path: str) -> str:
    parts = path.split("/")
    if len(parts) == 1:
        return "(root)"
    i = 0
    while i < len(parts) - 1 and parts[i].lower() in AREA_GENERIC and i < 3:
        i += 1
    ndirs = len(parts) - 1
    return "/".join(parts[:i + 2]) if ndirs > i + 1 else "/".join(parts[:ndirs])


def build_catalog(root: str, mods: Dict[str, Module], disc: Discovery, order: List[str], rank: Dict[str, float],
                  rd: "Renderer") -> List[Tuple[str, List[str], float]]:
    """Sections (title, lines, weight). Every line is derived from files by fixed rules; order inside a section = importance."""
    af = disc.all_files
    secs: List[Tuple[str, List[str], float]] = []
    # ---- purpose: README + manifest descriptions
    pl: List[str] = []
    readmes = sorted((r for r in af if r.rsplit("/", 1)[-1].lower() in README_NAMES), key=lambda r: (r.count("/"), r))[:2]
    for rel in readmes:
        title, summ, feats, heads = readme_facts(read_small(root, rel, 80_000), rel.lower().endswith(".rst"))
        if not (title or summ):
            continue
        pl.append(f'{rel}: "{title}"' + (f" - {summ}" if summ else ""))
        if feats:
            pl.append("  features: " + more_s(feats, 14))
        if heads:
            pl.append("  sections: " + " | ".join(clip(h, 40) for h in heads))
    pl += manifest_purpose(root, af)
    if not pl:
        pl.append("(no README or manifest description found: read the feature areas below)")
    secs.append(("purpose:", ["  " + x if not x.startswith("  ") else x for x in pl], 0.22))
    # ---- feature areas: folders ranked by importance
    areas: Dict[str, List[str]] = defaultdict(list)
    for p in order:
        areas[area_of(p)].append(p)
    rows: List[Tuple[float, str, str]] = []
    for a, ps in areas.items():
        docs: List[str] = []
        for p in ps[:4]:
            if mods[p].doc and clip(mods[p].doc, 70) not in docs:
                docs.append(clip(mods[p].doc, 70))
        names: List[str] = []
        for p in ps[:3]:
            m = mods[p]
            for s in m.syms:
                if s.kind in ("func", "class", "struct", "interface", "object", "trait") and not is_private(s, m.lang) and s.name not in names:
                    names.append(s.name)
        eff: Counter = Counter()
        for p in ps:
            for _, s in walk_syms(mods[p].syms):
                for e in s.effects:
                    eff[e] += 1
        nr = sum(len(mods[p].text.routes_def) for p in ps)
        nu = sum(len(mods[p].text.ui) for p in ps)
        nc = sum(len(mods[p].text.cli) for p in ps)
        row = f"  {a}/ | {len(ps)} files, {sum(mods[p].lines for p in ps)} lines"
        if docs:
            row += " | " + "; ".join(f'"{d}"' for d in docs[:3])
        if names:
            row += " | api: " + more(names, 6)
        if eff:
            row += " | io: " + ",".join(k for k, _ in sorted(eff.items(), key=lambda kv: (-kv[1], kv[0]))[:5])
        if nr:
            row += f" | http: {nr} routes"
        if nc:
            row += f" | cli: {nc} options"
        if nu:
            row += f" | ui: {nu} labels"
        rows.append((-round(sum(rank[p] for p in ps), 12), a, row))
    rows.sort()
    al = [r[2] for r in rows[:18]]
    if len(rows) > 18:
        al.append(f"  ... +{len(rows) - 18} more areas")
    secs.append(("feature areas (folder | size | what it says it does | public api | side effects), most important first:", al, 0.26))
    # ---- entry surfaces: the ways a user or another program talks to the software
    el: List[str] = []
    for title, getter, n in (("http routes:", lambda t: sorted(t.routes_def), 12), ("command line:", lambda t: sorted(t.cli), 10),
                             ("screens / navigation:", lambda t: sorted(t.screens), 12)):
        rws = [f"    {rd.sn(p)}: " + more_s(getter(mods[p].text), n) for p in order if getter(mods[p].text)]
        if rws:
            el.append("  " + title)
            el += rws[:30]
    nat = []
    for p in order:
        t = mods[p].text
        if t.native_defs or t.exports:
            nat.append(f"    {rd.sn(p)}: " + "; ".join(x for x in (("native module " + ",".join(sorted(t.native_defs))) if t.native_defs else "",
                                                                    ("exports " + more(sorted(t.exports), 8)) if t.exports else "") if x))
    if nat:
        el.append("  native code entry points:")
        el += nat[:20]
    secs.append(("entry surfaces:", el, 0.18))
    # ---- permissions and hardware
    pm = permission_lines(root, af)
    tally: Counter = Counter()
    for p in mods:
        for _, s in walk_syms(mods[p].syms):
            for e in s.effects:
                tally[e] += 1
    if tally:
        pm.append("code touches (functions per kind): " + ", ".join(f"{k}({v})" for k, v in sorted(tally.items(), key=lambda kv: (-kv[1], kv[0]))))
    secs.append(("permissions, hardware and side effects:", ["  " + x for x in pm], 0.10))
    # ---- UI text
    ul = ["  resource " + x for x in resource_strings(root, af)]
    for p in order[:60]:
        ui = sorted(mods[p].text.ui)
        if ui:
            ul.append(f"  {rd.sn(p)}: " + " | ".join(f'"{x}"' for x in ui[:10]) + (f" | +{len(ui) - 10} more" if len(ui) > 10 else ""))
    secs.append(("ui text (labels, titles, buttons the user sees):", ul, 0.16))
    # ---- file formats
    fm: Counter = Counter()
    for p in mods:
        t = mods[p].text
        seen = set(t.fmts)
        for r in t.refs:
            e = os.path.splitext(r)[1].lower().lstrip(".")
            if e in FMT_EXTS:
                seen.add("." + e)
        for e in seen:
            fm[e] += 1
    fl = ["  referenced in code: " + ", ".join(f"{k}({v})" for k, v in sorted(fm.items(), key=lambda kv: (-kv[1], kv[0]))[:30])] if fm else []
    secs.append(("file formats:", fl, 0.08))
    return secs


def waterfill(sizes: List[int], weights: List[float], budget: int) -> List[int]:
    """Give each section its natural size if it is small; split the rest by weight. Deterministic."""
    n = len(sizes)
    alloc = [0] * n
    active = list(range(n))
    rem = max(0, budget)
    while active:
        tw = sum(weights[i] for i in active) or 1.0
        hit = next((i for i in active if sizes[i] <= rem * weights[i] / tw), None)
        if hit is None:
            for i in active:
                alloc[i] = int(rem * weights[i] / tw)
            break
        alloc[hit] = sizes[hit]
        rem -= sizes[hit]
        active.remove(hit)
    return alloc


CAT_HEAD = ("## FEATURE CATALOG (what this software is for and what it can do; read this first. Built from README, manifests, "
            "UI text, routes and CLI flags; most important first)")


def catalog_lines(secs: List[Tuple[str, List[str], float]], budget: int) -> List[str]:
    secs = [s for s in secs if s[1]]
    if not secs:
        return [CAT_HEAD, "(no README, UI text, routes, CLI flags, permissions or file formats detected)"]
    sizes = [sum(sz(x) + 1 for x in ls) + sz(t) + 1 for t, ls, _ in secs]
    alloc = waterfill(sizes, [w for _, _, w in secs], budget - sz(CAT_HEAD) - 1)
    out = [CAT_HEAD]
    for (t, ls, _), a in zip(secs, alloc):
        out.append(t)
        out += fit_lines(ls, max(60, a - sz(t) - 1), "catalog lines")
    return out


# =============================================================================
# layer 2: real function bodies for the most important functions
# =============================================================================

def py_strip_docstring(raw: List[Tuple[int, str]]) -> List[Tuple[int, str]]:
    """Drop a function's leading docstring (layer 1 already shows its first line)."""
    depth = 0
    sig_end = -1
    for i, (_, t) in enumerate(raw):
        code = t.split("#", 1)[0]
        depth += sum(code.count(c) for c in "([{") - sum(code.count(c) for c in ")]}")
        if depth <= 0 and code.rstrip().endswith(":"):
            sig_end = i
            break
    if sig_end < 0:
        return raw
    j = sig_end + 1
    while j < len(raw) and (not raw[j][1].strip() or raw[j][1].strip().startswith("#")):
        j += 1
    if j >= len(raw):
        return raw
    m = re.match(r"\s*[rRuUbB]{0,2}(\"\"\"|''')", raw[j][1])
    if not m:
        return raw
    q = m.group(1)
    rest = raw[j][1][m.end():]
    k = j
    if q not in rest:
        k = j + 1
        while k < len(raw) and q not in raw[k][1]:
            k += 1
        if k >= len(raw):
            return raw
    return raw[:j] + raw[k + 1:]


def body_candidates(mods: Dict[str, Module]) -> List[Tuple[str, str, Sym]]:
    out: List[Tuple[str, str, Sym]] = []
    for p in sorted(mods):
        for q, s in walk_syms(mods[p].syms):
            if s.kind not in ("func", "method") or not s.has_body:
                continue
            span = s.end - s.line + 1
            if span < BODY_MIN_SPAN:
                continue
            if s.name.startswith("__") and s.name.endswith("__") and s.name != "__init__" and span < 12:
                continue
            if re.match(r"(?:get|set|is|has)[A-Z_]", s.name) and span <= 6:
                continue
            out.append((p, q, s))
    return out


def est_body_bytes(s: Sym) -> int:
    return (min(s.end - s.line + 1, BODY_FN_LINES) + 1) * BODY_EST_LINE + 40


def fn_worth(m: Module, q: str, s: Sym, indeg: Dict[Tuple[str, str], float]) -> float:
    """How much a function is worth reading in full: used by others, touches the outside world, real logic. Not size alone."""
    span = s.end - s.line + 1
    w = 1.0 + 1.5 * min(6.0, indeg.get((m.path, q), 0.0)) + 0.8 * len(s.effects)
    w += 0.04 * min(len(s.links), 25) + 0.03 * min(len(s.ext_uses), 20) + min(2.5, span / 25.0)
    if not is_private(s, m.lang):
        w += 1.0
    if s.name in ("main", "Main"):
        w += 4.0
    if s.raises:
        w += 0.4
    low = m.path.lower()
    if re.match(r"_?test", s.name) or "/test" in low or low.startswith("test"):
        w *= 0.4
    return w


def render_body(lang: str, src: List[str], s: Sym) -> Optional[Tuple[str, int]]:
    """Real source of one function, tidied: no blank lines, no leading docstring, dedented, long ones cut. None = not worth showing."""
    a, b = max(1, s.line), min(len(src), s.end)
    if b - a + 1 < BODY_MIN_SPAN:
        return None
    raw = [(n, src[n - 1].rstrip()) for n in range(a, b + 1)]
    if lang == "python":
        raw = py_strip_docstring(raw)
    nz = [(n, t) for n, t in raw if t.strip()]
    if len(nz) < 4:
        return None
    if lang in UI_JSX_LANGS and sum(1 for _, t in nz if t.lstrip().startswith(("<", "/>", "</"))) * 5 >= len(nz) * 2:
        return None                      # UI markup: says little about logic
    ind = min(len(t) - len(t.lstrip()) for _, t in nz)
    keep = nz[:BODY_FN_LINES]
    out = [t[ind:][:240] for _, t in keep]
    if len(nz) > BODY_FN_LINES:
        out.append(f"... {len(nz) - BODY_FN_LINES} more lines not shown (original L{nz[BODY_FN_LINES][0]}-L{b})")
    return "\n".join(out), len(nz)


def read_source_lines(path_abs: str) -> List[str]:
    try:
        with open(lp(path_abs), "rb") as fh:
            data = fh.read()
    except OSError:
        return []
    if data.startswith(b"\xef\xbb\xbf"):
        data = data[3:]
    return data.replace(b"\r\n", b"\n").decode("utf-8", "replace").split("\n")


def build_bodies(mods: Dict[str, Module], disc: Discovery, order: List[str], rank: Dict[str, float], rd: "Renderer",
                 cands: List[Tuple[str, str, Sym]], budget: int) -> Tuple[str, Dict[str, int]]:
    """Layer 2. budget 0 = unlimited. Greedy by (module importance x function worth); ties by path and line."""
    absmap = {fr.rel: fr.abs for fr in disc.files}
    rmax = max(rank.values()) if rank else 1.0
    umax = max([len(rd.used_by.get(p, [])) for p in mods] or [1]) or 1

    def mod_weight(p: str) -> float:
        m = mods[p]
        x = 0.05 + 0.6 * rank[p] / (rmax or 1.0) + 0.25 * len(rd.used_by.get(p, [])) / umax
        if m.entry:
            x += 0.3
        if rd.out_links.get(p) or rd.in_links.get(p):
            x += 0.15
        return x

    mw = {p: mod_weight(p) for p in mods}
    items = sorted(((-round(mw[p] * fn_worth(mods[p], q, s, rd.indeg), 9), p, s.line, q, s) for p, q, s in cands),
                   key=lambda t: t[:4])
    cache: Dict[str, List[str]] = {}
    chosen: List[Tuple[float, str, int, str, str, int]] = []      # (key, path, line, qual, text, nlines)
    used_mod: Counter = Counter()
    spent = [0]

    def fill(pool: list, cap: int) -> list:
        """Take items in importance order until the budget is used. cap = per-module byte limit (0 = none).
        Items skipped only because their module hit the cap are returned, so unused budget can flow back to them."""
        deferred: list = []
        pos = 0
        for _round in range(8):
            remaining = (budget - spent[0]) if budget else 0
            if budget and remaining < 300:
                break
            plan: list = []
            planned = 0
            while pos < len(pool) and (not budget or planned < remaining * 1.15):
                it = pool[pos]
                pos += 1
                e = est_body_bytes(it[4])
                if cap and used_mod[it[1]] + e > cap * 1.15:
                    deferred.append(it)
                    continue
                plan.append(it)
                planned += e
            for key, p, line, q, s in plan:
                if p not in cache:
                    cache[p] = read_source_lines(absmap.get(p, ""))
                r = render_body(mods[p].lang, cache[p], s)
                if r is None:
                    continue
                text, n = r
                blk = f"--- {q}  L{s.line}-{s.end}  ({n} lines)\n{text}\n"
                b = sz(blk)
                if cap and used_mod[p] + b > cap:
                    deferred.append((key, p, line, q, s))
                    continue
                chosen.append((key, p, line, q, blk, n))
                used_mod[p] += b
                spent[0] += b
            if pos >= len(pool):
                break
        return deferred

    left = fill(items, max(int(budget * BODY_MOD_FRAC), 4000) if budget else 0)
    left.sort(key=lambda t: t[:4])
    if left and (not budget or budget - spent[0] >= 300):
        fill(left, 0)
    spent = spent[0]
    if budget:
        chosen.sort(key=lambda t: t[:4])
        while chosen and spent > budget:
            c = chosen.pop()
            spent -= sz(c[4])
    stats = {"shown": len(chosen), "eligible": len(cands), "bytes": spent, "modules": len({c[1] for c in chosen})}
    if not chosen:
        return "", stats
    by_mod: Dict[str, List[Tuple[float, str, int, str, str, int]]] = defaultdict(list)
    for c in chosen:
        by_mod[c[1]].append(c)
    elig: Counter = Counter(p for p, _, _ in cands)
    parts = ["=" * 20 + " LAYER 2: FUNCTION BODIES (real source of the most important functions; the rest stay skeleton in layer 1) " + "=" * 20,
             f"# {len(chosen)} of {len(cands)} non-trivial functions shown from {len(by_mod)} modules ({spent} bytes). Chosen by module importance x function worth "
             f"(callers, side effects, real logic); each body is cut after {BODY_FN_LINES} lines; blank lines and leading docstrings are removed. "
             f"Anything not shown can be requested by the line range printed in layer 1.", ""]
    for p in order:
        if p not in by_mod:
            continue
        cs = sorted(by_mod[p], key=lambda t: t[2])
        parts.append(f"## {p}  ({len(cs)}/{elig[p]} functions shown)")
        for c in cs:
            parts.append(c[4].rstrip("\n"))
        parts.append("")
    return "\n".join(parts) + "\n", stats


def build_digest(opt: Options, progress_cb: Optional[Callable[[int, int, str], None]] = None) -> Result:
    """Build the digest. progress_cb(current, total, stage_label) is optional and never affects the output.
    total == 0 means 'still discovering files' (size unknown); afterwards current counts up to total."""
    root = os.path.abspath(opt.root)
    pg = {"cur": 0, "total": 0}

    def step(label: str) -> None:
        if progress_cb:
            progress_cb(pg["cur"], pg["total"], label)
        pg["cur"] += 1

    def tail_total(nm: int) -> int:     # 5 fixed stages + verify + render + 1 final tick
        return 7 + (nm if opt.verify else 0) + (0 if opt.map_only else nm) + 1

    if progress_cb:
        progress_cb(0, 0, "discovering files")
    disc = discover(root, opt.extra_ignore, opt.default_ignore, opt.gitignore, opt.hidden, opt.max_bytes, opt.follow_links,
                    (lambda n: progress_cb(0, 0, f"discovering files ({n} found)")) if progress_cb else None,
                    opt.only)
    nfiles = len(disc.files)
    pg["cur"] = 1
    pg["total"] = 1 + nfiles + tail_total(nfiles)
    mods: Dict[str, Module] = {}
    skipped = list(disc.skipped)
    jobs = opt.jobs if opt.jobs > 0 else min(8, os.cpu_count() or 1)
    if jobs > 1 and nfiles >= 16:
        # Parse in parallel, but CONSUME results in sorted file order, so the output is byte-identical to a serial run.
        old_stack = None
        try:
            old_stack = threading.stack_size(64 * 1024 * 1024)   # deep ASTs: Windows threads default to only 1 MB
        except (ValueError, RuntimeError):
            pass
        ex = ThreadPoolExecutor(max_workers=jobs)
        try:
            try:
                futs = [ex.submit(parse_one, fr, opt.use_ts) for fr in disc.files]   # workers start here
            finally:
                if old_stack is not None:
                    threading.stack_size(old_stack)
            for fr, fu in zip(disc.files, futs):
                label = f"parsing {fr.rel}"
                step(label)
                while True:             # poll, so a huge file never freezes the progress window / Ctrl+C / close button
                    try:
                        m, why = fu.result(timeout=0.05)
                        break
                    except FuturesTimeout:
                        if progress_cb:
                            progress_cb(pg["cur"], pg["total"], label)
                if m is None:
                    skipped.append((fr.rel, why))
                else:
                    mods[fr.rel] = m
        finally:
            ex.shutdown(wait=False, cancel_futures=True)   # also stops quickly when the progress window is closed
    else:
        for fr in disc.files:
            step(f"parsing {fr.rel}")
            m, why = parse_one(fr, opt.use_ts)
            if m is None:
                skipped.append((fr.rel, why))
            else:
                mods[fr.rel] = m
    pg["total"] = pg["cur"] + tail_total(len(mods))
    step("resolving imports")
    idx = Index(mods, disc.all_files, root)
    istats = resolve_imports(mods, idx)
    step("indexing symbols")
    st = build_symtab(mods)
    step("resolving calls")
    cstats = resolve_calls(mods, idx, st)
    step("linking cross-file references")
    links = build_links(root, mods, idx)
    nodes = sorted(mods)
    edges: Dict[str, Dict[str, int]] = {p: dict(mods[p].deps) for p in nodes}
    for l in links:
        if l.src in mods and l.dst in mods and l.kind != "ffi-call":
            if l.kind == "shared-name":
                continue
            edges[l.src][l.dst] = edges[l.src].get(l.dst, 0) + 1
    step("ranking modules")
    rank = pagerank(nodes, edges)
    order = sorted(nodes, key=lambda p: (-round(rank[p], 9), p))
    cycles = find_cycles(nodes, {p: dict(mods[p].deps) for p in nodes})
    manifests = read_manifests(root, disc.all_files)
    rd = Renderer(mods, order, rank, links, opt.raw_calls)

    # ---------- verification (renders every module at full detail once)
    vstats: Dict[str, object] = {}
    problems: List[str] = []
    if opt.verify:
        vstats, problems = verify_modules(mods, rd, opt.use_ts, lambda p: step(f"verifying {p}"))

    # ---------- facts shared by every layout of the digest
    name = os.path.basename(root) or root
    total_lines = sum(m.lines for m in mods.values())
    lang_lines: Counter = Counter()
    for m in mods.values():
        lang_lines[m.lang] += m.lines
    nsyms = sum(count_syms(m) for m in mods.values())
    modes = Counter(m.mode for m in mods.values())
    nsrc = len(disc.files)
    entries = [f"{rd.sn(p)} -> {', '.join(mods[p].entry)}" for p in nodes if mods[p].entry]
    others: Counter = Counter()
    for k, v in disc.other_ext.items():
        others[k] += v
    ext_total: Counter = Counter()
    for m in mods.values():
        for k, v in m.externals.items():
            ext_total[k] += v
    warns: List[str] = []
    for p in nodes:
        for n in mods[p].notes:
            warns.append(f"{p}: {n}")
    for rel, why in skipped:
        warns.append(f"skipped {rel}: {why}")
    for p in nodes:
        dyn = [q for q, s in walk_syms(mods[p].syms) if "dyn" in s.effects]
        if dyn:
            warns.append(f"{p}: dynamic features (eval/getattr/importlib...) in {more(dyn, 4)}")

    B = opt.max_out
    if opt.budget:
        B = min(B, opt.budget * 4) if B else opt.budget * 4
    if B:
        B = max(B, 1000)
    B_total = B                      # the whole digest (catalog + map + skeletons + bodies) must fit in this
    step("building feature catalog")
    cat_secs = build_catalog(root, mods, disc, order, rank, rd)
    cat_budget = int(B_total * CAT_SHARE) if B_total else CAT_CAP_UNLIMITED
    bcands = [] if opt.map_only else body_candidates(mods)
    reserve = 0
    if bcands and B_total:           # reserve room for bodies, but never more than they can actually use
        reserve = min(int(B_total * BODY_SHARE), int(sum(est_body_bytes(s) for _, _, s in bcands) * 1.1) + 400)
        B = max(1000, B_total - reserve)

    ver = ["", "=" * 20 + " VERIFY " + "=" * 20]
    ver.append(f"files: seen={len(disc.all_files)} source={nsrc} parsed={len(mods)} skipped={len(skipped)} "
               f"(parse modes: {', '.join(f'{k}={v}' for k, v in sorted(modes.items()))})")
    if opt.verify:
        ver.append(f"symbols extracted={vstats['extracted']} recovered-from-skeleton={vstats['recovered']} | "
                   f"round-trip (render -> re-parse -> compare): checked={vstats['checked']} ok={vstats['ok']} "
                   f"mismatch={len(problems)} not-checkable={vstats['n/a']}"
                   + (f" {vstats['na_reasons']}" if vstats['na_reasons'] else ""))
        for pr in problems[:(5 if B else 20)]:
            ver.append("PROBLEM " + pr)
    ver.append("layer 1: function bodies are replaced by facts; the symbol inventory is complete for every parsed file. "
               "layer 2 (if present): real bodies of the most important functions only; its header says how many were shown.")
    footer = "\n".join(ver) + "\n"

    def compact_index(omitted: List[str]) -> List[str]:
        groups: Dict[str, List[str]] = defaultdict(list)
        for p in omitted:
            groups[dirname(p)].append(p)
        rows = []
        for d, ps in groups.items():
            ps.sort(key=lambda x: (-rank[x], x))
            rows.append((-round(sum(rank[x] for x in ps), 12), d,
                         f"{d or '.'}/ | {len(ps)} files | {sum(mods[x].lines for x in ps)} lines | "
                         + more([x.rsplit('/', 1)[-1] for x in ps], 6)))
        rows.sort()
        return [r[2] for r in rows]

    def layer0(scale: Optional[float], omitted: Optional[List[str]]) -> str:
        """scale None = complete project map; otherwise every section is capped to a share of the byte limit."""
        def cap(lines: List[str], frac: float, what: str) -> List[str]:
            return lines if scale is None else fit_lines(lines, int(B * frac * scale), what)

        def n_(full: int, floor: int) -> int:
            return full if scale is None else max(floor, int(full * scale))

        L0: List[str] = []
        L0.append(f"# PROJECT DIGEST: {name}")
        L0.append(LEGEND.format(ver=VERSION))
        L0 += catalog_lines(cat_secs, cat_budget if scale is None else max(300, int(cat_budget * scale)))
        L0.append("")
        L0.append("## 0. SUMMARY")
        L0.append(f"source files: {len(mods)} ({total_lines} lines) | symbols: {nsyms} | all files seen: {len(disc.all_files)}")
        L0.append("languages: " + ", ".join(f"{k} {100 * v // max(1, total_lines)}% ({v} lines)" for k, v in sorted(lang_lines.items(), key=lambda kv: (-kv[1], kv[0]))[:12]))
        L0.append("parse quality: " + ", ".join(f"{k}={v}" for k, v in sorted(modes.items())) + "  (ast/ts = real parser, regex = approximate)")
        if entries:
            L0.append("entry points: " + more(entries, n_(10, 3)))
        if manifests:
            L0.append("")
            L0.append("## 1. MANIFESTS AND BUILD FILES")
            L0 += cap(manifests, 0.05, "manifest lines")
        L0.append("")
        L0.append("## 2. LAYOUT (directories collapsed where they hold no code of their own)")
        L0 += cap(render_tree(disc.dirs, mods, n_(90, 8)), 0.06, "layout lines")
        L0.append("")
        L0.append("## 3. KEY MODULES (ranked by how much of the project depends on them)")
        keyl: List[str] = []
        for p in [x for x in order if count_syms(mods[x]) or mods[x].deps][:n_(15, 5)]:
            m = mods[p]
            pub = []
            for s in m.syms:
                if m.exports_all and s.name not in m.exports_all:
                    continue
                if not is_private(s, m.lang) and s.kind not in ("var", "const", "field", "macro"):
                    pub.append(s.name)
            keyl.append(f"{rd.pos[p]:>3}. {rd.sn(p)}  rank={rank[p]:.4f} used-by={len(rd.used_by.get(p, []))} imports={len(m.deps)}"
                        + (f" | {more(pub, 8)}" if pub else ""))
        L0 += cap(keyl, 0.05, "key-module lines")
        L0.append("")
        if scale is None:
            L0.append("## 4. MODULE INDEX (path order)  path | lang | lines | symbols | purpose")
            for p in nodes:
                m = mods[p]
                L0.append(f"{p} | {m.lang} | {m.lines} | {count_syms(m)}" + (f' | "{m.doc}"' if m.doc else ""))
        else:
            L0.append("## 4. MODULE INDEX - only modules NOT expanded in layer 1 (size limit), by folder: folder | files | lines | top modules")
            L0 += cap(compact_index(omitted or []) or ["(none: every module is expanded in layer 1)"], 0.12, "folders")
        if others:
            L0.append("non-code files not parsed: " + more([f"{k}({v})" for k, v in sorted(others.items(), key=lambda kv: (-kv[1], kv[0]))], n_(14, 5)))
        L0.append("")
        L0.append("## 5. CROSS-LANGUAGE LINKS AND CROSS-FILE REFERENCES (heuristic: strings, build files, routes)")
        L0 += cap(render_links(links, mods, rd), 0.06, "links")
        L0.append("")
        L0.append("## 6. IMPORT CYCLES")
        cyc: List[str] = []
        if cycles:
            for c in cycles[:10]:
                cyc.append(" <-> ".join(rd.sn(x) for x in c[:8]) + (f" (+{len(c) - 8})" if len(c) > 8 else ""))
        else:
            cyc.append("(none)")
        L0 += cap(cyc, 0.02, "cycles")
        L0.append("")
        L0.append("## 7. EXTERNAL DEPENDENCIES (imported, not part of this project; stdlib omitted)")
        L0.append(more([f"{k}({v})" for k, v in sorted(ext_total.items(), key=lambda kv: (-kv[1], kv[0]))], n_(40, 8)) or "(none)")
        L0.append("")
        L0.append("## 8. WARNINGS AND LIMITS")
        L0 += cap(warns[:60] if warns else ["(none)"], 0.04, "warnings")
        if len(warns) > 60:
            L0.append(f"... {len(warns) - 60} more warnings")
        L0.append(f"import resolution: internal={istats['internal']} external={istats['external']} unresolved-relative={istats['unresolved_relative']}"
                  f" | calls: total={cstats['calls']} resolved={cstats['resolved']} guessed(~)={cstats['guessed']}")
        return "\n".join(L0) + "\n"

    L1_TITLE = "=" * 20 + " LAYER 1: MODULE SKELETONS (most depended-on first) " + "=" * 20 + "\n"
    mod_order: List[str] = [] if opt.map_only else list(order)

    holder: Dict[str, str] = {"body": ""}

    def finish(body: str) -> Tuple[str, str]:
        holder["body"] = body
        t = body + footer
        dg = hashlib.sha256(t.encode("utf-8")).hexdigest()
        return t + f"content-sha256: {dg}\n", dg

    # ---------- does the complete digest already fit?
    full_l0 = layer0(None, None)
    full_sz: Dict[str, int] = {}
    for p in mod_order:
        step(f"rendering {p}")
        full_sz[p] = sz(rd.module_text(mods[p], 3)) + 1
    full_total = sz(full_l0) + (sz(L1_TITLE) + 1 + sum(full_sz.values()) if mod_order else 0) + sz(footer) + 90
    limited = bool(B) and full_total > B
    expanded_note = f"{len(mod_order)}/{len(mod_order)}"
    if not limited:
        parts = [full_l0]
        if mod_order:
            parts.append(L1_TITLE)
            for p in mod_order:
                parts.append(rd.module_text(mods[p], 3))
        text, digest = finish("\n".join(parts))
    else:
        # ---------- over the limit: value-per-byte greedy selection
        if progress_cb:
            progress_cb(pg["cur"], pg["total"], f"fitting size limit ({B} bytes)")
        STEPS = ((0, 0, 1.0), (1, 8, 2.2), (1, 24, 1.3), (1, 0, 1.0), (2, 0, 0.9), (3, 0, 0.4))   # (level, symbol cap, value)
        var: Dict[str, List[list]] = {}
        w: Dict[str, float] = {}
        rmax = max(rank.values()) if rank else 1.0
        umax = max([len(rd.used_by.get(p, [])) for p in nodes] or [1]) or 1
        for p in mod_order:
            m = mods[p]
            vs: List[list] = []
            prev = None
            for lv, cp, val in STEPS:
                t = rd.module_text_capped(m, lv, cp)
                if vs and t == prev:
                    vs[-1][2] += val
                    continue
                vs.append([lv, cp, val, sz(t) + 1])
                prev = t
            var[p] = vs
            x = 0.05 + 0.6 * rank[p] / (rmax or 1.0) + 0.25 * len(rd.used_by.get(p, [])) / umax
            if m.entry:
                x += 0.3
            if rd.out_links.get(p) or rd.in_links.get(p):
                x += 0.15
            if m.doc:
                x += 0.05
            if count_syms(m) == 0:
                x *= 0.2
            w[p] = x

        def pick(idx: Dict[str, int], budget: int) -> None:
            heap: List[Tuple[float, str, int, int]] = []

            def push(p: str) -> None:
                k = idx[p] + 1
                if k >= len(var[p]):
                    return
                cost = var[p][k][3] - (var[p][k - 1][3] if k else 0)
                heapq.heappush(heap, (-round(w[p] * var[p][k][2] / max(1, cost), 12), p, k, cost))

            for p in mod_order:
                push(p)
            spent = 0
            while heap:
                _, p, k, cost = heapq.heappop(heap)
                if idx[p] != k - 1:
                    continue
                if cost <= 0 or spent + cost <= budget:
                    idx[p] = k
                    spent += max(0, cost)
                    push(p)

        def assemble(l0: str, idx: Dict[str, int]) -> str:
            parts = [l0]
            if mod_order:
                parts.append(L1_TITLE)
                exp = [p for p in mod_order if idx[p] >= 0]
                kinds: Counter = Counter()
                for p in exp:
                    lv, cp = var[p][idx[p]][0], var[p][idx[p]][1]
                    kinds[{(3, 0): "full", (2, 0): "with-calls", (1, 0): "signatures", (0, 0): "names-only"}.get((lv, cp), "partial-signatures")] += 1
                parts.append(f"# size limit {B} bytes: {len(exp)}/{len(mod_order)} modules expanded by importance "
                             f"({', '.join(f'{k}={v}' for k, v in sorted(kinds.items()))}); "
                             f"{len(mod_order) - len(exp)} lower-ranked modules are only summarised in section 4\n")
                for p in exp:
                    lv, cp = var[p][idx[p]][0], var[p][idx[p]][1]
                    parts.append(rd.module_text_capped(mods[p], lv, cp))
            return "\n".join(parts)

        text = ""
        digest = ""
        done = False
        body = ""
        idx: Dict[str, int] = {}
        for scale in (1.0, 0.7, 0.5, 0.35, 0.2):
            base_l0 = layer0(scale, [])
            index_cap = int(B * 0.12 * scale)
            trim = 0
            for _attempt in range(4):
                avail = B - sz(base_l0) - index_cap - sz(footer) - 90 - sz(L1_TITLE) - 700 - trim
                idx = {p: -1 for p in mod_order}
                if mod_order and avail > 0:
                    pick(idx, avail)
                    l0 = layer0(scale, [p for p in mod_order if idx[p] < 0])
                    spare = sz(base_l0) + index_cap - sz(l0)
                    if spare > 0:
                        pick(idx, spare)
                        l0 = layer0(scale, [p for p in mod_order if idx[p] < 0])
                else:
                    l0 = layer0(scale, list(mod_order))
                body = assemble(l0, idx)
                text, digest = finish(body)
                if sz(text) <= B:
                    done = True
                    break
                trim += sz(text) - B + 64
            if done:
                break
        if not done:       # last resort: cut at a line boundary
            room = max(0, B - sz(footer) - 90 - 60)
            cut = body.encode("utf-8")[:room].decode("utf-8", "ignore")
            cut = cut[: cut.rfind("\n") + 1] + f"# TRUNCATED to fit {B} bytes\n"
            text, digest = finish(cut)
        expanded_note = f"{sum(1 for p in mod_order if idx.get(p, -1) >= 0)}/{len(mod_order)}"
    bstats: Dict[str, int] = {"shown": 0, "eligible": len(bcands), "bytes": 0, "modules": 0}
    if bcands:
        step("selecting function bodies")
        sk_body = holder["body"]
        room = (B_total - sz(sk_body) - sz(footer) - 90 - 400) if B_total else 0
        if not B_total or room > 600:
            for _try in range(4):
                btxt, bstats = build_bodies(mods, disc, order, rank, rd, bcands, room)
                if not btxt:
                    break
                t2, d2 = finish(sk_body + "\n" + btxt)
                if not B_total or sz(t2) <= B_total:
                    text, digest = t2, d2
                    break
                bstats = {"shown": 0, "eligible": len(bcands), "bytes": 0, "modules": 0}
                room -= sz(t2) - B_total + 64
                if room < 600:
                    break
    stats = {"files": len(mods), "lines": total_lines, "symbols": nsyms, "tokens_est": est_tokens(text),
             "source_tokens_est": sum(fr.size for fr in disc.files) // 4, "skipped": len(skipped),
             "modes": dict(modes), "verify": vstats, "sha256": digest, "links": len(links), "cycles": len(cycles),
             "ts_available": any(m.mode == "ts" for m in mods.values()),
             "missing_grammars": sorted({m.lang for m in mods.values() if m.mode == "regex" and m.lang in TS_PACKAGES}),
             "bytes": sz(text), "max_bytes": B_total, "limited": limited, "expanded": expanded_note,
             "bodies": bstats["shown"], "bodies_eligible": bstats["eligible"], "bodies_bytes": bstats["bytes"],
             "catalog_bytes": sz("\n".join(catalog_lines(cat_secs, cat_budget))),
             "lang_lines": dict(lang_lines), "entries": entries[:3],
             "top_modules": [(rd.sn(p), len(rd.used_by.get(p, []))) for p in order
                             if count_syms(mods[p]) or mods[p].deps][:5],
             "ext_top": [k for k, _ in sorted(ext_total.items(), key=lambda kv: (-kv[1], kv[0]))[:6]],
             "cross_lang": sum(1 for l in links if l.kind in ("native-lib", "ffi-call", "subprocess", "http", "shared-name")
                               and (l.dst not in mods or lang_group(mods[l.dst].lang) != lang_group(mods[l.src].lang)))}
    if progress_cb:
        progress_cb(pg["total"], pg["total"], "done")
    return Result(text, stats, not problems, problems)


# =============================================================================
# self-test: builds a small polyglot project and checks the digest
# =============================================================================

def selftest_files() -> Dict[str, str]:
    return {
        "app/__init__.py": "",
        "app/main.py": '''"""Entry point."""
import ctypes
import subprocess
import requests
from app.core import db
from app.core.db import connect, Session
from . import helpers

lib = ctypes.CDLL("ocr_engine.dll")
LIMIT = 10


def run(path: str) -> int:
    """Run OCR on a file."""
    s = connect(path)
    lib.ocr_run(path.encode())
    subprocess.run(["node", "web/worker.js"])
    r = requests.get("http://localhost:5000/api/items")
    helpers.log("x")
    return db.count(s)


class Engine(Session):
    def __init__(self, p):
        self.p = p

    def go(self):
        return self.helper2()

    def helper2(self):
        raise ValueError("x")


if __name__ == "__main__":
    run("a")
''',
        "app/core/__init__.py": "",
        "app/core/db.py": '''"""Database layer."""
import sqlite3
from app import helpers

MAX_RETRIES = 3
_cache = {}


class Session:
    """A connection wrapper."""

    def __init__(self, path, timeout=5.0):
        self.path = path
        self.timeout = timeout
        self.conn = None

    def query(self, sql):
        """Run a query."""
        self.conn = sqlite3.connect(self.path)
        cur = self.conn.cursor()
        cur.execute(sql)
        return cur.fetchall()


def connect(path):
    helpers.log("connect")
    return Session(path)


def count(session):
    global _cache
    _cache = {}
    return len(session.query("select 1"))
''',
        "app/helpers.py": "def log(msg):\n    print(msg)\n",
        "server/routes.py": 'from flask import Flask\napp = Flask(__name__)\n\n@app.route("/api/items")\ndef items():\n    return "[]"\n',
        "native/CMakeLists.txt": "add_library(ocr_engine SHARED ocr_engine.cpp)\n",
        "native/ocr_engine.cpp": '#include <cstdio>\nextern "C" __declspec(dllexport) int ocr_run(const char* p) { FILE* f = fopen(p, "r"); return f ? 1 : 0; }\n'
                                 'namespace ocr { class Box { public: int get() const { return v; } private: int v; }; }\n',
        "web/worker.js": "const { add } = require('./util');\nprocess.on('message', (m) => add(m, 1));\n",
        "web/util.js": '/** Adds numbers */\nexport function add(a, b) { if (a < 0) throw new Error("neg"); return a + b; }\n'
                       'export const triple = (x) => { return add(x, add(x, x)); };\nclass Counter { inc() { this.n += 1; } }\nmodule.exports = { add, triple };\n',
        "web/api.js": "import { add } from './util';\nexport async function load() { const r = await fetch('/api/items'); return add(1, 2); }\n",
        "web/App.js": "import { NativeModules } from 'react-native';\nexport function focus() { return NativeModules.PennyEditor.focus(); }\n",
        "android/PennyModule.kt": 'package com.penny.editor\n\nclass PennyModule(ctx: Context) {\n    fun getName() = "PennyEditor"\n'
                                  '    fun focus(x: Int): Boolean { return helper(x) }\n    private fun helper(x: Int): Boolean { return x > 0 }\n}\n',
        "bad/broken.py": "def (:\n    pass\n",
    }


def run_selftest() -> int:
    tmp = tempfile.mkdtemp(prefix="distill_selftest_")
    failures: List[str] = []

    def check(cond: bool, label: str):
        print(("PASS  " if cond else "FAIL  ") + label)
        if not cond:
            failures.append(label)

    try:
        for rel, content in selftest_files().items():
            full = os.path.join(tmp, *rel.split("/"))
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(content)
        r1 = build_digest(Options(root=tmp))
        r2 = build_digest(Options(root=tmp))
        t = r1.text
        have_ts = {l: get_ts_parser(l) is not None for l in ("javascript", "cpp", "kotlin")}
        print("tree-sitter grammars:", ", ".join(f"{k}={'yes' if v else 'no'}" for k, v in have_ts.items()))
        check(r1.stats["sha256"] == r2.stats["sha256"], "deterministic: two runs give identical output")
        check(r1.ok, "round-trip verification has no problems" + ("" if r1.ok else f" {r1.problems[:2]}"))
        for needle in ("def run(path: str) -> int", "class Engine(Session)", "def query(self, sql)", "MAX_RETRIES = 3",
                       "def connect(path)", "def log(msg)", "def items()", "@app.route('/api/items')"):
            check(needle in t, f"python symbol kept: {needle}")
        check(bool(re.search(r"calls: .*db\.py:connect", t)), "internal call resolved across modules (run -> db.py:connect)")
        check("global-write: _cache" in t, "global write detected")
        check("raises: ValueError" in t, "raise detected")
        check("touches: db" in t or "touches: db," in t, "side-effect tag 'db' detected")
        check("attrs: path, timeout, conn" in t, "instance attributes listed")
        check("broken.py" in t and "regex fallback" in t, "syntax-error file reported and handled by fallback")
        check(bool(re.search(r"native-lib: .*main\.py -> .*ocr_engine\.cpp", t)), "link: python -> C++ native library (via CMake target)")
        check(bool(re.search(r"ffi-call: .*main\.py:run -> .*ocr_engine\.cpp:ocr_run", t)), "link: ffi call run() -> ocr_run")
        check(bool(re.search(r"subprocess: .*main\.py -> .*worker\.js", t)), "link: python spawns web/worker.js")
        check(bool(re.search(r"http: .*main\.py -> .*routes\.py", t)), "link: HTTP client -> Flask route")
        if have_ts["javascript"]:
            check("export function add(a, b)" in t, "js function signature kept")
            check("module.exports = { add, triple }" in t, "js module.exports listed")
            check(bool(re.search(r"http: .*api\.js -> .*routes\.py", t)), "link: fetch('/api/items') -> Flask route")
            check("raises: Error" in t, "js throw detected")
            check(bool(re.search(r"imports: .*util\.js", t)), "js relative import resolved")
        if have_ts["cpp"]:
            check("int ocr_run(const char* p)" in t, "c++ extern C function kept")
            check("class Box" in t, "c++ class inside namespace kept")
        if have_ts["kotlin"] and have_ts["javascript"]:
            check("fun focus(x: Int): Boolean" in t, "kotlin function kept")
            check(bool(re.search(r"shared-name: .*(App\.js|PennyModule\.kt) <-> .*\(PennyEditor\)", t)), "link: JS bridge name <-> Kotlin native module")
        check("content-sha256:" in t, "digest carries its own content hash")
        events: List[Tuple[int, int, str]] = []
        r3 = build_digest(Options(root=tmp), lambda c, tt, lb: events.append((c, tt, lb)))
        check(r3.stats["sha256"] == r1.stats["sha256"], "progress callback does not change the output")
        known = [e for e in events if e[1] > 0]
        check(bool(known) and known[-1][0] == known[-1][1], "progress reaches 100%")
        check([e[0] for e in known] == sorted(e[0] for e in known) and all(e[0] <= e[1] for e in known),
              "progress is monotonic and never exceeds total")
        # --- size limit on a bigger synthetic project: hub module must survive, output must fit and be deterministic
        big = os.path.join(tmp, "big_project")
        os.makedirs(os.path.join(big, "pkg"))
        with open(os.path.join(big, "pkg", "hub.py"), "w", encoding="utf-8") as fh:
            fh.write('\"\"\"Central hub.\"\"\"\n\ndef hub_func(x):\n    return x\n')
        for i in range(300):
            with open(os.path.join(big, "pkg", f"mod{i:03d}.py"), "w", encoding="utf-8") as fh:
                fh.write(f'\"\"\"Module {i}.\"\"\"\nfrom pkg.hub import hub_func\n\n\ndef work_{i}(a, b):\n    return hub_func(a) + b\n\n\n'
                         f'class Thing{i}:\n    def go(self):\n        return work_{i}(1, 2)\n')
        lim = 20000
        b1 = build_digest(Options(root=big, max_out=lim))
        b2 = build_digest(Options(root=big, max_out=lim))
        check(len(b1.text.encode("utf-8")) <= lim, f"size limit respected ({len(b1.text.encode('utf-8'))} <= {lim} bytes)")
        check(b1.stats["sha256"] == b2.stats["sha256"], "size-limited output is deterministic")
        check("def hub_func(x)" in b1.text, "most important module kept when pruning")
        check("content-sha256:" in b1.text and b1.stats["limited"], "limited digest is complete and flagged")
        b3 = build_digest(Options(root=big, max_out=5000, map_only=True))
        check(len(b3.text.encode("utf-8")) <= 5000, "map-only digest also respects a tiny limit")
        b4 = build_digest(Options(root=big, max_out=0))
        check(not b4.stats["limited"] and len(b4.text) > len(b1.text), "max_out=0 means unlimited")
        ext = os.path.join(tmp, "extra_syntax")
        os.makedirs(ext)
        with open(os.path.join(ext, "aliases.py"), "w", encoding="utf-8") as fh:
            fh.write("type Alias = int | str\ntype Pair[T] = tuple[T, T]\n\n\ndef first[T](xs: list[T]) -> T:\n    return xs[0]\n")
        with open(os.path.join(ext, "shapes.c"), "w", encoding="utf-8") as fh:
            fh.write("enum Big { " + ", ".join(f"V{i}" for i in range(30)) + " };\nint a = 1, b = 2;\nvoid f(void), g(void);\n")
        ex = build_digest(Options(root=ext, max_out=0))
        if sys.version_info >= (3, 12):
            check("type Alias = int | str" in ex.text and "type Pair[T]" in ex.text and "def first[T]" in ex.text,
                  "python 3.12 type aliases and type parameters kept")
        if get_ts_parser("c") is not None:
            check("int b = 2;" in ex.text and "void g(void);" in ex.text, "comma-separated C declarators all kept")
            check(ex.ok, "enum with >24 members survives round-trip verification" + ("" if ex.ok else f" {ex.problems[:2]}"))
        pj = build_digest(Options(root=big, max_out=0, jobs=4))
        ps = build_digest(Options(root=big, max_out=0, jobs=1))
        check(pj.stats["sha256"] == ps.stats["sha256"], "parallel parsing gives byte-identical output to serial parsing")
        # --- feature catalog (purpose, permissions, UI text, CLI flags, formats) and layer-2 function bodies
        cp = os.path.join(tmp, "catalog_project")
        files = {
            "README.md": "# Penny Scanner\n\nScans paper documents and exports them to PDF.\n\n## Features\n- Auto scanner for paper pages\n- Export PDF\n\n## License\nMIT\n",
            "package.json": '{"name": "penny", "description": "Document scanner app"}',
            "android/app/src/main/AndroidManifest.xml": '<manifest><uses-permission android:name="android.permission.CAMERA"/>'
                                                        '<application android:label="@string/app_name"/></manifest>',
            "android/app/src/main/res/values/strings.xml": '<resources><string name="app_name">Penny</string>'
                                                           '<string name="no_kb">No Keyboard Mode</string></resources>',
            "src/cli.py": 'import argparse\nfrom core import convert\n\n\ndef main():\n    ap = argparse.ArgumentParser()\n'
                          '    ap.add_argument("--output", "-o", help="Write the result to this file")\n    a = ap.parse_args()\n    ext = ".pdf"\n'
                          '    res = convert(["a"], "pdf")\n    with open(a.output, "w") as fh:\n        fh.write("".join(res))\n',
            "src/core.py": '"""Core conversion logic."""\n\n\ndef convert(items, fmt):\n    """Long docstring that must be dropped."""\n'
                           '    out = []\n\n    for it in items:\n        if fmt == "pdf":\n            out.append(it.upper())\n'
                           '        else:\n            out.append(it.lower())\n    return out\n',
            "src/App.js": "export function App() {\n  return (\n    <View>\n      <Text>Export PDF</Text>\n"
                          "      <Button title=\"Auto Scanner\" onPress={go} />\n    </View>\n  );\n}\n",
        }
        for rel, content in files.items():
            full = os.path.join(cp, *rel.split("/"))
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(content)
        c1 = build_digest(Options(root=cp))
        c2 = build_digest(Options(root=cp))
        ct = c1.text
        check(c1.stats["sha256"] == c2.stats["sha256"], "catalog + bodies: two runs give identical output")
        check(ct.find("## FEATURE CATALOG") != -1 and ct.find("## FEATURE CATALOG") < ct.find("## 0. SUMMARY"), "feature catalog comes before the project map")
        check("Scans paper documents" in ct and "Auto scanner for paper pages" in ct, "catalog: README summary and feature bullets")
        check("Document scanner app" in ct, "catalog: manifest description")
        check("CAMERA=camera" in ct, "catalog: android permission")
        check("--output/-o: Write the result to this file" in ct, "catalog: CLI flag with its help text")
        check('"Auto Scanner"' in ct and '"Export PDF"' in ct, "catalog: UI labels from code")
        check('"No Keyboard Mode"' in ct, "catalog: UI labels from strings.xml")
        check(".pdf(" in ct, "catalog: file formats")
        check("LAYER 2: FUNCTION BODIES" in ct and "out.append(it.upper())" in ct, "layer 2: real function body included")
        check("Long docstring that must be dropped" not in ct.split("LAYER 2: FUNCTION BODIES")[1], "layer 2: leading docstring removed")
        check(ct.index("--- convert") < ct.index("--- App") if "--- App" in ct else True, "layer 2: most important module first")
        c3 = build_digest(Options(root=cp, map_only=True))
        check("LAYER 2" not in c3.text.split("HOW TO READ")[1].split("\n\n")[-1] and "--- convert" not in c3.text, "map-only digest has no function bodies")
        c4 = build_digest(Options(root=cp, max_out=9000))
        check(len(c4.text.encode("utf-8")) <= 9000, f"catalog + bodies respect a small size limit ({len(c4.text.encode('utf-8'))} <= 9000)")
        seen_stages = {e[2].split(" ")[0] for e in events}
        check({"discovering", "parsing", "resolving", "ranking", "verifying", "rendering"} <= seen_stages,
              "progress reports every stage")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print()
    print("SELFTEST " + ("PASSED" if not failures else f"FAILED ({len(failures)} checks)"))
    return 0 if not failures else 1


# =============================================================================
# progress display (zero dependencies: tkinter window for the GUI picker, \r bar for the terminal)
# =============================================================================

class ProgressCancelled(Exception):
    """Raised from the GUI progress callback when the user closes the progress window."""


def fit_tail(s: str, n: int) -> str:
    """Fit s into n chars, keeping the END (file names matter more than leading folders)."""
    if n <= 0:
        return ""
    return s if len(s) <= n else (("..." + s[-(n - 3):]) if n > 3 else s[-n:])


class TermProgress:
    """Single-line in-place progress bar on stderr (ASCII only, safe for cmd.exe)."""

    def __init__(self, stream=None):
        self.stream = stream or sys.stderr
        self.last = 0.0
        self.spin = 0
        self.shown = False
        self.cols = 79

    def _write(self, text: str) -> None:
        enc = getattr(self.stream, "encoding", None) or "utf-8"
        try:
            self.stream.write(text.encode(enc, "replace").decode(enc, "replace"))
            self.stream.flush()
        except (OSError, ValueError):
            pass

    def __call__(self, cur: int, total: int, label: str) -> None:
        final = total > 0 and cur >= total
        now = time.monotonic()
        if not final and now - self.last < 0.05:
            return
        self.last = now
        try:
            self.cols = max(40, shutil.get_terminal_size((80, 24)).columns - 1)
        except (OSError, ValueError):
            self.cols = 79
        width = 24
        if total > 0:
            frac = min(1.0, cur / total)
            full = int(round(width * frac))
            bar, pct = "#" * full + "-" * (width - full), f"{int(frac * 100):3d}%"
        else:
            cells = ["-"] * width
            cells[self.spin % width] = "#"
            self.spin += 1
            bar, pct = "".join(cells), " ..."
        head = f"[{bar}] {pct} "
        self._write("\r" + (head + fit_tail(label, self.cols - len(head))).ljust(self.cols))
        self.shown = True

    def close(self) -> None:
        if self.shown:
            self._write("\r" + " " * self.cols + "\r")
            self.shown = False


def pick_folder_gui() -> Tuple[object, str]:
    """Native folder picker. Returns (hidden Tk root, folder), or (None, "") when cancelled."""
    import tkinter as tk
    from tkinter import filedialog
    win = tk.Tk()
    win.withdraw()                       # hide the blank root window
    try:
        win.attributes("-topmost", True)
    except Exception:
        pass
    try:
        folder = filedialog.askdirectory(parent=win, title="Step 1 of 2: choose the project folder (its files appear in the next window)", mustexist=True)
    except Exception:
        win.destroy()
        raise
    if not folder:                       # "" or () when cancelled / closed
        win.destroy()
        return None, ""
    return win, str(folder)


class CheckTree:
    """Tick state for a file tree (no GUI code). "" is the project root; folders derive their state from files."""

    def __init__(self, files: Iterable[str]):
        self.files = set(files)
        self.ticked = set(self.files)                    # everything starts ticked
        self.children: Dict[str, Set[str]] = defaultdict(set)
        self.under: Dict[str, Set[str]] = defaultdict(set)
        for f in self.files:
            parts = f.split("/")
            for i in range(len(parts)):
                parent, node = "/".join(parts[:i]), "/".join(parts[:i + 1])
                self.children[parent].add(node)
                self.under[parent].add(f)
                self.under[node].add(f)

    def ordered(self, node: str) -> List[str]:           # folders first, then files, by name
        return sorted(self.children.get(node, ()), key=lambda p: (p in self.files, p.lower(), p))

    def state(self, node: str) -> str:
        n = len(self.under[node] & self.ticked)
        return "none" if not n else ("all" if n == len(self.under[node]) else "some")

    def set(self, nodes: Iterable[str], on: bool) -> None:
        for node in nodes:
            if on:
                self.ticked |= self.under[node]
            else:
                self.ticked -= self.under[node]

    def toggle(self, nodes: List[str]) -> None:
        if nodes:
            self.set(nodes, self.state(nodes[0]) != "all")

    def result(self) -> Optional[Set[str]]:
        """None when everything is ticked, so a full scan behaves exactly as before."""
        return None if self.ticked == self.files else set(self.ticked)


GUI_DARK = {"bg": "#1e1f22", "panel": "#2b2d30", "fg": "#e6e6e6", "muted": "#8b8e93", "sel": "#2f6fba", "btn": "#3a3d41", "hi": "#4a4e53"}
GUI_LIGHT = {"bg": "#f0f0f0", "panel": "#ffffff", "fg": "#000000", "muted": "#6d6d6d", "sel": "#0078d7", "btn": "#e1e1e1", "hi": "#e5f1fb"}


def apply_gui_theme(win, dark: bool) -> None:
    """Dark / light look for every ttk widget of the window (picker and progress window share it)."""
    from tkinter import ttk
    st = ttk.Style(win)
    if not hasattr(win, "_distill_theme0"):
        win._distill_theme0 = st.theme_use()
        win._distill_bg0 = win.cget("bg")
    win._distill_dark = bool(dark)
    if not dark and win._distill_theme0 != "clam":
        st.theme_use(win._distill_theme0)             # the platform's own look, exactly as before
        win.configure(bg=win._distill_bg0)
        return
    c = GUI_DARK if dark else GUI_LIGHT
    st.theme_use("clam")                              # the only built-in theme that honours custom colours everywhere
    win.configure(bg=c["bg"])
    st.configure(".", background=c["bg"], foreground=c["fg"], fieldbackground=c["panel"], troughcolor=c["panel"],
                 bordercolor=c["btn"], lightcolor=c["btn"], darkcolor=c["btn"], focuscolor=c["btn"])
    st.configure("TFrame", background=c["bg"])
    st.configure("TLabel", background=c["bg"], foreground=c["fg"])
    st.configure("TButton", background=c["btn"], foreground=c["fg"], bordercolor=c["btn"], padding=(10, 3))
    st.map("TButton", background=[("disabled", c["bg"]), ("active", c["hi"])], foreground=[("disabled", c["muted"])])
    st.configure("TCheckbutton", background=c["bg"], foreground=c["fg"], indicatorbackground=c["panel"],
                 indicatorforeground=c["fg"])
    st.map("TCheckbutton", background=[("active", c["bg"])], indicatorbackground=[("pressed", c["hi"])])
    st.configure("Treeview", background=c["panel"], fieldbackground=c["panel"], foreground=c["fg"], bordercolor=c["bg"])
    st.map("Treeview", background=[("selected", c["sel"])], foreground=[("selected", "#ffffff")])
    st.configure("Vertical.TScrollbar", background=c["btn"], troughcolor=c["panel"], arrowcolor=c["fg"], bordercolor=c["bg"])
    st.map("Vertical.TScrollbar", background=[("active", c["hi"])])
    st.configure("Horizontal.TProgressbar", background=c["sel"], troughcolor=c["panel"], bordercolor=c["bg"])


def pick_files_gui(win, root: str, files: Iterable[str]) -> Tuple[bool, Optional[Set[str]]]:
    """Checkbox tree of the project. Returns (start_scan, ticked files or None for all)."""
    import tkinter as tk
    from tkinter import ttk
    model = CheckTree(files)
    marks = {"all": "\u2611", "some": "\u25a3", "none": "\u2610"}
    done = tk.IntVar(win, 0)                             # 1 = scan, -1 = cancel
    win.title("distill - choose what to scan: " + fit_tail(os.path.basename(root) or root, 40))
    win.resizable(True, True)
    win.geometry("620x560")
    frm = ttk.Frame(win, padding=10)
    frm.pack(fill="both", expand=True)
    ttk.Label(frm, text="Everything is ticked. Click the arrow to open a folder; click a name to tick / untick it. "
                        "Then press Scan.", wraplength=590).pack(anchor="w")
    bottom = ttk.Frame(frm)
    bottom.pack(side="bottom", fill="x", pady=(8, 0))
    mid = ttk.Frame(frm)
    mid.pack(fill="both", expand=True, pady=(8, 0))
    tree = ttk.Treeview(mid, show="tree", selectmode="extended")
    bar = ttk.Scrollbar(mid, orient="vertical", command=tree.yview)
    tree.configure(yscrollcommand=bar.set)
    bar.pack(side="right", fill="y")
    tree.pack(side="left", fill="both", expand=True)
    count = ttk.Label(bottom)
    count.pack(side="left")
    dark = tk.IntVar(win, 1 if getattr(win, "_distill_dark", False) else 0)
    ttk.Checkbutton(bottom, text="Dark mode", variable=dark,
                    command=lambda: apply_gui_theme(win, bool(dark.get()))).pack(side="left", padx=(18, 0))
    ids: Dict[str, str] = {}                             # tree item id -> path
    stack = [("", "")]
    while stack:
        node, item = stack.pop()
        for child in model.ordered(node):
            iid = f"n{len(ids)}"
            ids[iid] = child
            tree.insert(item, "end", iid=iid, open=False)    # one level at a time
            stack.append((child, iid))

    def refresh() -> None:
        for iid, p in ids.items():
            tail = "" if p in model.files else "/"
            tree.item(iid, text=f"{marks[model.state(p)]}  {p.rsplit('/', 1)[-1]}{tail}")
        count.configure(text=f"{len(model.ticked)} of {len(model.files)} files ticked")
        scan.state(["!disabled"] if model.ticked else ["disabled"])

    def click(e):
        item = tree.identify_row(e.y)
        if not item or "indicator" in tree.identify_element(e.x, e.y) or e.state & 0x5:
            return None                                  # expand arrow or Ctrl/Shift: default behaviour
        tree.selection_set(item)
        tree.focus(item)
        tree.focus_set()
        model.toggle([ids[item]])
        refresh()
        return "break"

    def space(_e):
        model.toggle([ids[i] for i in tree.selection()])
        refresh()
        return "break"

    def everything(on: bool) -> None:
        model.set([""], on)
        refresh()

    scan = ttk.Button(bottom, text="Scan", command=lambda: done.set(1))
    scan.pack(side="right")
    ttk.Button(bottom, text="Cancel", command=lambda: done.set(-1)).pack(side="right", padx=6)
    ttk.Button(bottom, text="Select none", command=lambda: everything(False)).pack(side="right")
    ttk.Button(bottom, text="Select all", command=lambda: everything(True)).pack(side="right", padx=6)
    tree.bind("<Button-1>", click)
    tree.bind("<space>", space)
    win.protocol("WM_DELETE_WINDOW", lambda: done.set(-1))
    refresh()
    win.deiconify()
    win.wait_variable(done)
    ok = done.get() == 1
    frm.destroy()
    win.withdraw()
    win.geometry("")                                     # let the progress window size itself
    return ok, model.result()


class GuiProgress:
    """Small non-blocking tkinter progress window; driven by calling update() from the progress callback."""

    def __init__(self, win, name: str):
        import tkinter as tk
        from tkinter import ttk
        self.tk, self.win = tk, win
        self.cancelled = False
        self.last = 0.0
        self.mode = "determinate"
        win.title("distill - " + fit_tail(name, 40))
        win.resizable(False, False)
        win.protocol("WM_DELETE_WINDOW", self._on_close)
        frm = ttk.Frame(win, padding=14)
        frm.grid(row=0, column=0)
        self.label = ttk.Label(frm, text="Starting...", width=64, anchor="w")
        self.label.grid(row=0, column=0, sticky="w")
        self.bar = ttk.Progressbar(frm, length=440, mode="determinate", maximum=100, value=0)
        self.bar.grid(row=1, column=0, pady=(8, 0), sticky="ew")
        self.pct = ttk.Label(frm, text="", anchor="e")
        self.pct.grid(row=2, column=0, sticky="e")
        win.deiconify()
        win.update()

    def _on_close(self) -> None:
        self.cancelled = True

    def __call__(self, cur: int, total: int, label: str) -> None:
        if self.cancelled:
            raise ProgressCancelled()
        final = total > 0 and cur >= total
        now = time.monotonic()
        if not final and now - self.last < 0.04:
            return
        self.last = now
        try:
            if total > 0:
                if self.mode != "determinate":
                    self.bar.stop()
                    self.bar.configure(mode="determinate")
                    self.mode = "determinate"
                self.bar.configure(maximum=total, value=cur)
                self.pct.configure(text=f"{int(100 * min(1.0, cur / total))}%")
            else:
                if self.mode != "indeterminate":
                    self.bar.configure(mode="indeterminate")
                    self.mode = "indeterminate"
                self.bar.step(6)
                self.pct.configure(text="")
            self.label.configure(text=fit_tail(label, 64))
            self.win.update()
        except self.tk.TclError:
            self.cancelled = True
        if self.cancelled:
            raise ProgressCancelled()


def gui_close(win) -> None:
    if win is not None:
        try:
            win.destroy()
        except Exception:
            pass


def gui_message(win, error: bool, text: str) -> None:
    try:
        from tkinter import messagebox
        (messagebox.showerror if error else messagebox.showinfo)("distill", text, parent=win)
    except Exception:
        pass


# =============================================================================
# command line
# =============================================================================

def say(msg: str):
    enc = getattr(sys.stdout, "encoding", None) or "utf-8"
    sys.stdout.write(msg.encode(enc, "replace").decode(enc, "replace") + "\n")


LANG_NAMES = {"cpp": "C++", "c": "C", "c_sharp": "C#", "javascript": "JavaScript", "typescript": "TypeScript",
              "tsx": "TSX", "python": "Python", "kotlin": "Kotlin", "java": "Java", "go": "Go", "rust": "Rust",
              "ruby": "Ruby", "php": "PHP", "swift": "Swift", "scala": "Scala", "lua": "Lua", "dart": "Dart",
              "bash": "Shell", "batch": "Batch", "powershell": "PowerShell", "sql": "SQL", "objc": "Objective-C"}


def print_overview(st: Dict[str, object]) -> None:
    """A few key facts about the project, shown directly in the console."""
    ll: Dict[str, int] = st.get("lang_lines") or {}      # type: ignore[assignment]
    total = sum(ll.values())
    say("")
    say("  PROJECT OVERVIEW")
    say(f"  {st['files']} source files | {st['lines']:,} lines | {st['symbols']:,} symbols")
    if total:
        say("  Languages (share of code lines):")
        items = sorted(ll.items(), key=lambda kv: (-kv[1], kv[0]))
        for k, v in items[:8]:
            pct = 100.0 * v / total
            say(f"    {LANG_NAMES.get(k, k):<12}{('<1%' if pct < 1 else f'{pct:.0f}%'):>5}   {'#' * max(1, int(pct / 5))}")
        if len(items) > 8:
            rest = sum(v for _, v in items[8:])
            say(f"    {'others':<12}{100.0 * rest / total:>4.0f}%")
    if st.get("entries"):
        say("  Entry points: " + ", ".join(e.split(" ->")[0] for e in st["entries"]))   # type: ignore[union-attr]
    if st.get("top_modules"):
        say("  Core modules: " + ", ".join(f"{n} ({u})" for n, u in st["top_modules"]))   # type: ignore[union-attr]
    if st.get("ext_top"):
        say("  Main external deps: " + ", ".join(st["ext_top"]))          # type: ignore[arg-type]
    say(f"  Cross-language links: {st['cross_lang']} | import cycles: {st['cycles']}")


def pip_name(lang: str) -> str:
    mod = TS_PACKAGES[lang][0]
    return mod.replace("_", "-")


def main(argv: Optional[List[str]] = None) -> int:
    sys.setrecursionlimit(20000)
    ap = argparse.ArgumentParser(prog="distill.py", description="Deterministic whole-project distiller: code-shaped digest for AI.")
    ap.add_argument("project", nargs="?", default=None, help="project folder (omit it to pick the folder in a dialog)")
    ap.add_argument("-o", "--output", help="output file (default: <project folder>/<project name>.digest.txt)")
    ap.add_argument("--max-kb", type=int, default=150, help="HARD limit on the digest size in KB (1 KB = 1000 bytes, default 150, 0 = unlimited); least important detail is dropped first")
    ap.add_argument("--budget", type=int, default=0, help="optional extra limit in tokens (~4 bytes each); the stricter of --budget and --max-kb wins")
    ap.add_argument("--map-only", action="store_true", help="write only Layer 0 (project map)")
    ap.add_argument("--pick", action="store_true", help="tick / untick files and folders before scanning (automatic when no project is given)")
    ap.add_argument("--ignore", action="append", default=[], metavar="NAME", help="extra directory name to skip (repeatable)")
    ap.add_argument("--no-default-ignore", action="store_true", help="do not skip node_modules, build, dist, .venv ...")
    ap.add_argument("--no-gitignore", action="store_true", help="do not read the root .gitignore")
    ap.add_argument("--include-hidden", action="store_true", help="also scan dot-folders")
    ap.add_argument("--max-bytes", type=int, default=2_000_000, help="skip source files larger than this (default 2000000)")
    ap.add_argument("--follow-links", action="store_true", help="follow symlinked folders (loop-safe)")
    ap.add_argument("--no-treesitter", action="store_true", help="use only ast (Python) and the regex fallback")
    ap.add_argument("--raw-calls", action="store_true", help="also list every unresolved callee name (bigger output)")
    ap.add_argument("--jobs", type=int, default=0, help="parser threads (default: auto = CPU count up to 8; 1 = serial). Output is identical for any value")
    ap.add_argument("--no-verify", action="store_true", help="skip the render/re-parse verification")
    ap.add_argument("--stdout", action="store_true", help="print the digest instead of writing a file")
    ap.add_argument("--check", action="store_true", help="run twice; exit 1 if output differs or verification finds problems")
    ap.add_argument("--selftest", action="store_true", help="run the built-in end-to-end test")
    a = ap.parse_args(argv)
    if a.selftest:
        return run_selftest()
    gui_win = None
    if a.project is None:
        try:
            gui_win, picked = pick_folder_gui()
        except Exception as e:           # tkinter missing, or no display
            say(f"error: no project folder given and the folder picker is unavailable ({type(e).__name__}: {e})")
            say("       run: python distill.py <project folder>")
            return 2
        if not picked:
            return 0                     # dialog cancelled or closed: clean exit
        root = os.path.abspath(picked)
    else:
        root = os.path.abspath(a.project)
    if not os.path.isdir(root):
        say(f"error: not a folder: {root}")
        gui_close(gui_win)
        return 2
    opt = Options(root=root, budget=a.budget, map_only=a.map_only, extra_ignore=a.ignore,
                  default_ignore=not a.no_default_ignore, gitignore=not a.no_gitignore, hidden=a.include_hidden,
                  max_bytes=a.max_bytes, follow_links=a.follow_links, use_ts=not a.no_treesitter,
                  raw_calls=a.raw_calls, verify=not a.no_verify, max_out=max(0, a.max_kb) * 1000, jobs=a.jobs)
    if a.pick or a.project is None:
        try:
            if gui_win is None:
                import tkinter as tk
                gui_win = tk.Tk()
                gui_win.withdraw()
            found = discover(root, opt.extra_ignore, opt.default_ignore, opt.gitignore, opt.hidden,
                             opt.max_bytes, opt.follow_links).all_files
            ok, opt.only = pick_files_gui(gui_win, root, found)
        except Exception as e:
            say(f"error: the file selection window is unavailable ({type(e).__name__}: {e})")
            gui_close(gui_win)
            return 2
        if not ok:
            gui_close(gui_win)
            return 0
    rc = 0
    try:
        progress = None
        if gui_win is not None:
            progress = GuiProgress(gui_win, os.path.basename(root) or root)
        elif not a.stdout:
            progress = TermProgress()
        try:
            res = build_digest(opt, progress)
        except ProgressCancelled:
            say("cancelled")
            gui_close(gui_win)
            for stream in (sys.stdout, sys.stderr):
                try:
                    stream.flush()
                except Exception:
                    pass
            os._exit(0)             # in-flight parser threads are non-daemon: do not wait for them
        finally:
            if isinstance(progress, TermProgress):
                progress.close()
        if a.check:
            res2 = build_digest(opt)
            same = res.stats["sha256"] == res2.stats["sha256"]
            say(f"determinism check: {'OK (identical output)' if same else 'FAILED (outputs differ)'}")
            if not same or not res.ok:
                rc = 1
        data = res.text.encode("utf-8")
        if a.stdout:
            sys.stdout.flush()
            sys.stdout.buffer.write(data)
            sys.stdout.flush()
        else:
            default_name = f"{os.path.basename(root) or 'project'}.digest.txt"
            out = a.output or os.path.join(root, default_name)
            try:
                with open(lp(os.path.abspath(out)), "wb") as fh:
                    fh.write(data)
            except OSError as e:
                if a.output:
                    raise
                say(f"warning: cannot write into {root} ({e.strerror or e}); writing to the current folder instead")
                out = default_name
                with open(lp(os.path.abspath(out)), "wb") as fh:
                    fh.write(data)
            st = res.stats
            say(f"wrote {os.path.abspath(out)}")
            say(f"  {st['files']} source files, {st['lines']} lines, {st['symbols']} symbols, {st['links']} cross-file links, {st['cycles']} import cycles")
            say(f"  digest {st['bytes']:,} bytes ~{st['tokens_est']} tokens (source ~{st['source_tokens_est']} tokens)"
                + (f" | size limit {st['max_bytes']:,} bytes applied: {st['expanded']} modules expanded, the rest summarised by importance" if st.get("limited") else ""))
            v = st.get("verify") or {}
            if v:
                say(f"  verify: round-trip checked={v['checked']} ok={v['ok']} mismatch={len(res.problems)} not-checkable={v['n/a']}")
            for pr in res.problems[:5]:
                say("  PROBLEM " + pr)
            print_overview(st)
            miss = st.get("missing_grammars") or []
            if miss:
                pk = sorted({pip_name(l) for l in miss})
                say("  note: these languages used the weak regex parser; for real parsing run:")
                say("        pip install tree-sitter " + " ".join(pk))
            if gui_win is not None:
                gui_message(gui_win, False, f"Digest written:\n{os.path.abspath(out)}\n\n"
                                            f"{st['files']} source files, ~{st['tokens_est']} tokens")
        return rc
    except Exception as e:
        if gui_win is not None:
            gui_message(gui_win, True, f"{type(e).__name__}: {e}")
        raise
    finally:
        gui_close(gui_win)


if __name__ == "__main__":
    sys.exit(main())
