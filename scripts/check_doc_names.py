#!/usr/bin/env python3
"""Check that the code names and paths the documentation quotes still exist.

Scans the inline code spans (`...`) of the maintained documents (not CHANGELOG.md, which records
history) and checks two kinds of span:

- **paths** (`Services/ABox/Materialize.lean`, `scripts/check_layers.py`): the file or directory
  exists, relative to the repository root, to `packages/sabrina/`, to
  `packages/sabrina/Sabrina/`, or as the tail of some file's path;
- **code names** (`materializeCertified_sound_complete`, `Claim.Holds`,
  `core_complete`): a span that looks like code (an underscore, a lower-to-upper case change,
  or a dotted name) must have its last component appear as a word in the source files (Lean,
  Python, C, shell, workflows). Lean's `?` / `!` suffixes are ignored.

The word check is deliberately loose: it catches names that were renamed or deleted, which is
how documentation goes stale, without parsing Lean. Exits 1 and lists the missing names.

    python3 scripts/check_doc_names.py [--docs ROADMAP.md ARCHITECTURE.md ...]
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ["README.md", "ROADMAP.md", "ARCHITECTURE.md", "CLI_USAGE.md", "packages/sabrina/README.md"]
CODE_SUFFIXES = {".lean", ".py", ".c", ".h", ".sh", ".yml", ".yaml", ".toml", ".json"}
SKIP_DIRS = {".lake", ".git", "node_modules", "__pycache__"}
PATH_BASES = ["", "packages/sabrina/", "packages/sabrina/Sabrina/", "packages/sabrina/Proofs/"]
PATH_SUFFIXES = (".lean", ".py", ".yml", ".yaml", ".md", ".json", ".c", ".sh", ".toml", ".cff", ".txt")

# Spans that look like code but name nothing in this repository (other tools, standards,
# examples, placeholders).
ALLOW = {
    "native_decide", "Lean.ofReduceBool",          # Lean itself
    "cake_lpr",                                     # an external proof checker
    "SubObjectProperty",                            # ROBOT's axiom generator
    "description-logic-501/502",                    # W3C test identifiers
    "Calculi/Tableau/SROIQD/Search/Heuristics/",    # planned module directory (ROADMAP)
}

SPAN = re.compile(r"(?<!`)`([^`\n]+)`(?!`)")
DATA_NAME = re.compile(r"^ore_ont_\d+$")  # benchmark ontologies, not code
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*[?!]?$")
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def tracked() -> list[str]:
    """Files under version control, so a local run checks what CI checks."""
    try:
        out = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True, check=True).stdout
        return [l for l in out.splitlines() if l]
    except (OSError, subprocess.CalledProcessError):
        return [p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
                if p.is_file() and not any(part in SKIP_DIRS for part in p.relative_to(ROOT).parts)]


def source_files() -> list[Path]:
    return [ROOT / f for f in tracked()
            if Path(f).suffix in CODE_SUFFIXES or Path(f).name in {"lakefile.lean", "lean-toolchain"}]


def code_words(files: list[Path]) -> set[str]:
    words: set[str] = set()
    for p in files:
        try:
            words.update(WORD.findall(p.read_text(encoding="utf-8", errors="ignore")))
        except OSError:
            pass
    return words


def all_paths() -> list[str]:
    """Tracked files and their directories."""
    files = tracked()
    dirs = {"/".join(f.split("/")[:i]) for f in files for i in range(1, f.count("/") + 1)}
    return files + sorted(dirs)


def spans(text: str) -> list[tuple[int, str]]:
    """Inline code spans with their line numbers, outside fenced code blocks."""
    out, fenced = [], False
    for n, line in enumerate(text.splitlines(), 1):
        if line.lstrip().startswith("```"):
            fenced = not fenced
            continue
        if not fenced:
            out.extend((n, m.group(1).strip()) for m in SPAN.finditer(line))
    return out


def is_path(s: str) -> bool:
    if " " in s or any(c in s for c in "<>*$={}|") or "..." in s or s.startswith(("-", "http")):
        return False
    return "/" in s and (s.endswith("/") or s.endswith(PATH_SUFFIXES) or "." not in s.rsplit("/", 1)[-1])


def path_exists(s: str, paths: list[str]) -> bool:
    """`s` as written, or as a module name (`Saturation/Graph` for `.../Saturation/Graph.lean`)."""
    s = s.rstrip("/").removeprefix("./")
    if s.startswith(".lake/"):
        return True  # build output
    for cand in (s, s + ".lean"):
        if any(p == cand or p == base + cand or p.endswith("/" + cand) for p in paths for base in PATH_BASES):
            return True
    return False


def looks_like_code(s: str) -> bool:
    if not IDENT.match(s):
        return False
    core = s.rstrip("?!")
    return "_" in core or "." in core or bool(re.search(r"[a-z][A-Z]", core))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--docs", nargs="*", default=DOCS)
    args = ap.parse_args()

    words = code_words(source_files())
    paths = all_paths()
    missing: list[str] = []
    checked = 0
    for doc in args.docs:
        f = ROOT / doc
        if not f.exists():
            continue
        for line, s in spans(f.read_text(encoding="utf-8")):
            if s in ALLOW or DATA_NAME.match(s):
                continue
            if is_path(s):
                checked += 1
                if not path_exists(s, paths):
                    missing.append(f"{doc}:{line}: path `{s}`")
            elif looks_like_code(s):
                last = s.rstrip("?!").split(".")[-1]
                if last.endswith(("_", "'")) or len(last) < 3:
                    continue
                checked += 1
                if last not in words and last not in ALLOW:
                    missing.append(f"{doc}:{line}: name `{s}`")
    if missing:
        print(f"{len(missing)} documented name(s) or path(s) not found in the code ({checked} checked):")
        for m in missing:
            print("  " + m)
        return 1
    print(f"OK: {checked} documented names and paths exist.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
