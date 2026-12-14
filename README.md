# Codebase-Digest

**Turn any large code project into a clean, lightweight summary file (~100 KB) so AI tools like Claude, ChatGPT, and Gemini can understand your entire codebase at once.**

Instead of pasting thousands of lines of raw code—or hitting file size limits—`distill.py` scans your project locally using static code analysis (no AI required) and builds a single `.digest.txt` file containing your project structure, important files, function signatures, and how everything connects.

---

## Why Use This?

- **Fits in Any AI Chat:** Automatically keeps the output under **100 KB** (~25,000 tokens) by default using smart importance ranking, so AI tools read the entire file without cutting off the bottom.
- **No AI Summarization Hallucinations:** 100% deterministic static analysis. Every file path, line number, function signature, and dependency is extracted directly from your actual source code.
- **Multi-Language & Cross-Bridge Support:** Works across Python, JavaScript/TypeScript, C/C++, Kotlin, Java, Swift/Objective-C, Go, Rust, Bash, and more—and even detects links between different languages (like React Native JS calling Android Kotlin or C++ JNI modules).
- **Zero-Config GUI Picker:** Just run the script or double-click it to pick any folder on your computer.

---

## Quick Start

### 1. Install Optional Multi-Language Parser (Recommended)
Python files work out of the box with zero dependencies. For JavaScript, TypeScript, C/C++, Kotlin, Java, Rust, Go, and other languages, install `tree-sitter-language-pack`:

```bash
pip install tree-sitter tree-sitter-language-pack
```

### 2. Run It
Run with no arguments to open a folder picker window:

```bash
python distill.py
```

Or pass a project folder directly from the command line:

```bash
python distill.py /path/to/your/project
```

This generates `<project-name>.digest.txt` right next to `distill.py` (or in your current folder). Simply upload that `.digest.txt` file to Claude, Gemini, or ChatGPT and start asking questions about your project.

---

## Command-Line Options

| Command | What It Does |
| :--- | :--- |
| `python distill.py` | Opens a folder picker and generates a **100 KB** digest (default). |
| `python distill.py /path/to/repo` | Analyzes the specified project folder. |
| `python distill.py /path/to/repo --max-kb 200` | Increases the size cap to **200 KB** for larger context windows. |
| `python distill.py /path/to/repo --max-kb 0` | Disables the size cap (outputs full skeletons for every file). |
| `python distill.py /path/to/repo -o out.txt` | Saves the digest to a custom output file path. |
| `python distill.py --selftest` | Runs the built-in verification suite to confirm everything works properly. |

---

## What's Inside a `.digest.txt` File?

1. **Project Summary & Manifests:** Total file/line counts, language breakdown, entry points, and dependencies (`package.json`, `build.gradle`, `pyproject.toml`, etc.).
2. **Folder Layout:** A clean directory map showing where your code lives.
3. **Key Modules (PageRank):** The most depended-on files in your project ranked by importance.
4. **Module Index:** Summarized directory listing of lower-ranked files so nothing is ever silently hidden.
5. **Cross-Language Links:** Bridges between JS/Native modules, FFI calls, shared constants, and build scripts.
6. **Import Cycles & External Libraries:** Circular dependency detection and third-party packages used.
7. **Code Skeletons (Layer 1):** Real code signatures with function bodies stripped out, annotated with exact line ranges (`L10-45`), internal calls, exceptions raised, and side effects (`fs`, `net`, `db`, `io`, etc.).
8. **Verification Footer:** Round-trip syntax check and a deterministic `SHA-256` hash.

---

## License

MIT
