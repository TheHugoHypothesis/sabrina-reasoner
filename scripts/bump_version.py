#!/usr/bin/env python3
"""Set SABRINA's version everywhere it is written down.

    python3 scripts/bump_version.py 1.5.0              # lakefiles, CITATION.cff, package README
    python3 scripts/bump_version.py 1.5.0 --changelog  # also turn `## Unreleased` into `## v1.5.0 (date)`
    python3 scripts/bump_version.py 1.5.0 --check      # exit 1 if any file disagrees; change nothing

A leading `v` is accepted (`v1.5.0`). `.github/workflows/prepare-release.yml` and `release.yml`
call this.
"""
from __future__ import annotations

import argparse
import datetime as dt
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# (file, pattern with one group around the version, replacement template)
TARGETS = [
    ("lakefile.lean", r'(version := v!")([^"]*)(")', r"\g<1>{v}\g<3>"),
    ("packages/sabrina/lakefile.lean", r'(version := v!")([^"]*)(")', r"\g<1>{v}\g<3>"),
    ("CITATION.cff", r'^(version: ")([^"]*)(")', r"\g<1>{v}\g<3>"),
    ("packages/sabrina/README.md", r"(certificate verification library \(`v)([^`]*)(`\))", r"\g<1>{v}\g<3>"),
]


def current(text: str, pattern: str) -> str | None:
    m = re.search(pattern, text, re.M)
    return m.group(2) if m else None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("version")
    ap.add_argument("--date", default=dt.date.today().isoformat())
    ap.add_argument("--changelog", action="store_true")
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    v = a.version.removeprefix("v")
    if not re.fullmatch(r"\d+\.\d+\.\d+", v):
        print(f"not a MAJOR.MINOR.PATCH version: {a.version}", file=sys.stderr)
        return 2

    bad = []
    for rel, pat, rep in TARGETS:
        p = ROOT / rel
        text = p.read_text(encoding="utf-8")
        found = current(text, pat)
        if found is None:
            print(f"{rel}: version field not found", file=sys.stderr)
            return 2
        if found != v:
            bad.append(f"{rel}: {found}")
            if not a.check:
                p.write_text(re.sub(pat, rep.format(v=v), text, count=1, flags=re.M), encoding="utf-8")

    cff = ROOT / "CITATION.cff"
    text = cff.read_text(encoding="utf-8")
    if not a.check:
        if re.search(r"^date-released:", text, re.M):
            text = re.sub(r'^date-released:.*$', f'date-released: "{a.date}"', text, count=1, flags=re.M)
        else:
            text = re.sub(r'^(version: .*)$', rf'\1\ndate-released: "{a.date}"', text, count=1, flags=re.M)
        cff.write_text(text, encoding="utf-8")

    if a.changelog and not a.check:
        cl = ROOT / "CHANGELOG.md"
        text = cl.read_text(encoding="utf-8")
        if f"## v{v} " in text:
            print(f"CHANGELOG.md already has v{v}")
        elif "## Unreleased" in text:
            text = text.replace("## Unreleased", f"## Unreleased\n\n## v{v} ({a.date})", 1)
            cl.write_text(text, encoding="utf-8")
        else:
            print("CHANGELOG.md has no `## Unreleased` heading", file=sys.stderr)
            return 2

    if a.check:
        for b in bad:
            print(f"version mismatch, expected {v}: {b}")
        return 1 if bad else 0
    print(f"version {v}: " + (", ".join(b.split(":")[0] for b in bad) if bad else "already set"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
