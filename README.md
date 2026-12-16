# Codebase-Digest

**Turn any large code project into one clean, lightweight text file (~150 KB) so AI tools like Claude, ChatGPT, and Gemini understand your entire codebase at once: what the software is for, how it is built, and how its most important functions actually work.**

Instead of pasting thousands of lines of raw code, or hitting file size limits, `distill.py` scans your project locally using static code analysis (no AI required) and builds a single `.digest.txt` file with a feature catalog, project structure, ranked key files, function signatures, cross-file connections, and the real source of the functions that matter most.

---

## Why Use This?

- **Answers "what does this software do?" on page one:** A Feature Catalog sits at the top of the digest: purpose, features, UI labels, CLI commands, HTTP routes, permissions, and supported file formats. No more "this is just a skeleton."
- **Includes real function code, not only signatures:** The most important functions are shown with their actual bodies, so an AI can write safe edits without asking you for full files.
- **Fits in any AI chat:** Output stays under **150 KB** (~37,000 tokens) by default. Everything is ranked by importance, and the least important detail is dropped first.
- **No AI summarization, no hallucinations:** 100% deterministic static analysis. Every path, line number, signature, and dependency comes straight from your source. The same project and picks give a byte-identical file every time.
- **Multi-language and cross-bridge support:** Python, JavaScript/TypeScript, C/C++, Kotlin, Java, Swift/Objective-C, Go, Rust, Bash, and more. It also detects links between languages (for example React Native JS calling Android Kotlin, or C++ JNI modules).
- **Zero-config GUI picker with dark mode:** Run the script with no arguments, pick a folder, tick or untick any folders and files, and press Scan. A **Dark mode** checkbox is in the picker window.
- **One file, no switches:** Everything is automatic and always on. The size of your selection is the only dial (see below).

---

## Quick Start

### 1. Install the optional multi-language parser (recommended)

Python files work out of the box with zero dependencies. For JavaScript, TypeScript, C/C++, Kotlin, Java, Rust, Go, and other languages, install `tree-sitter-language-pack`:

```bash
pip install tree-sitter tree-sitter-language-pack
```

Without it, those languages fall back to a weaker regex scanner. The digest says so in its warnings.

### 2. Run it

Run with no arguments to open the folder picker:

```bash
python distill.py
```

Or pass a project folder directly:

```bash
python distill.py /path/to/your/project
```

The digest is written as `<project-name>.digest.txt` inside the project folder (or the current folder if that is not writable). Upload that single file to Claude, Gemini, or ChatGPT and start asking questions about your project.

---

## Choosing What Goes In

The picker shows every folder and file ticked. Click the arrow to open a folder, click a name to tick or untick it, then press **Scan**.

Your selection decides how deep the digest goes, because the size limit is fixed:

| What you pick | What you get |
| :--- | :--- |
| A few files or one feature folder | Nearly every non-trivial function shown with its full body |
| The whole project | The full map and skeletons, plus real bodies for the top-ranked functions only |

To pick files from the command line, add `--pick`.

---

## Command-Line Options

| Command | What It Does |
| :--- | :--- |
| `python distill.py` | Opens the folder picker and generates a **150 KB** digest (default). |
| `python distill.py /path/to/repo` | Analyzes the specified project folder. |
| `python distill.py /path/to/repo --pick` | Opens the file picker for that folder before scanning. |
| `python distill.py /path/to/repo --max-kb 250` | Raises the size cap to **250 KB** for larger context windows. |
| `python distill.py /path/to/repo --max-kb 0` | Removes the size cap: full map, every skeleton, and the body of every non-trivial function. |
| `python distill.py /path/to/repo -o out.txt` | Saves the digest to a custom output path. |
| `python distill.py /path/to/repo --map-only` | Writes only the Feature Catalog and project map (Layer 0). |
| `python distill.py /path/to/repo --check` | Runs twice and confirms the output is identical. |
| `python distill.py --selftest` | Runs the built-in verification suite. |

---

## What's Inside a `.digest.txt` File?

1. **Feature Catalog (first):** What the software is for and what it can do, built from fixed rules, not guesses:
   - **Purpose:** README title, summary, feature bullets, and headings, plus descriptions from `package.json`, `pyproject.toml`, `Cargo.toml`, `pubspec.yaml`, `pom.xml`, and app manifests.
   - **Feature areas:** folders ranked by importance, with size, module docstrings, public API names, and side effects.
   - **Entry surfaces:** CLI flags and subcommands with their help text, HTTP routes, screens and navigation names, and native module entry points.
   - **Permissions and hardware:** Android permissions and components, iOS usage descriptions, browser-extension permissions, and a tally of code side effects.
   - **UI text:** labels, titles, and buttons from code and from `strings.xml`, iOS `.strings`, and i18n `json`/`arb` files.
   - **File formats:** formats the code reads, writes, or converts (`.pdf`, `.png`, `.onnx`, and so on).
2. **Project Summary and Manifests:** Total file and line counts, language breakdown, entry points, and build files.
3. **Folder Layout:** A clean directory map showing where the code lives.
4. **Key Modules (PageRank):** The most depended-on files, ranked by importance.
5. **Module Index:** Summary of lower-ranked files so nothing is silently hidden.
6. **Cross-Language Links:** Bridges between JS and native modules, FFI calls, subprocess and HTTP calls, shared constants, and build scripts.
7. **Import Cycles and External Libraries:** Circular dependencies and third-party packages used.
8. **Layer 1, Code Skeletons:** Real code signatures with bodies replaced by facts: exact line ranges (`L10-45`), internal calls, exceptions raised, and side effects (`fs`, `net`, `db`, `io`, and others).
9. **Layer 2, Function Bodies:** The real source of the most important functions.
   - Chosen by module importance and function worth (callers, side effects, real logic), not size alone.
   - Trivial wrappers, getters, and UI markup are skipped.
   - Each body is cut after 55 lines, with a marker showing what was left out.
   - Blank lines and leading docstrings are removed to save space.
   - The Layer 2 header states how many functions were shown and how many were not.
10. **Verification Footer:** A round-trip syntax check and a deterministic `SHA-256` hash.

### How the size limit is shared

| Part | Rough share of the limit |
| :--- | :--- |
| Feature Catalog | ~8% |
| Map and skeletons | the rest (~60%) |
| Function bodies | up to ~32% |

Unused space flows back, so small projects stay small. Within every part, the most important items come first and the least important are cut first. The digest always states what was cut.

---

## Limits

- Everything is static analysis. Dynamic dispatch, reflection, `eval`, and runtime-built names are not followed; such functions are flagged `dyn`.
- UI labels and CLI flags are found by pattern rules. Some projects will show a few odd strings, and lowercase single-word labels can be missed.
- If a project has no README or manifest description, the catalog says so and falls back to module docstrings and folder names.
- Feature areas are grouped by folder, so flat projects group coarsely.
- Without tree-sitter, non-Python languages use the approximate regex parser.

---

## License

MIT
