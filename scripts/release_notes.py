#!/usr/bin/env python3
"""Write the text of a GitHub release: what is new, a download table by system, and all changes.

    python3 scripts/release_notes.py v1.5.0 [--dist dist] > notes.md

What is new and the changes come from the version's section in CHANGELOG.md (or `## Unreleased`,
if the version has none yet). Everything above its first `###` heading is shown; the rest folds
open. With `--dist`, the table shows file sizes, and a missing file is an error.
`.github/workflows/release.yml` calls this.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = "https://github.com/TheHugoHypothesis/sabrina-reasoner"
PROGRAMS = ("sabrina-query", "sabrina-session", "sabrina-dev")
# (system, processor, name in the files, archive ending, program ending, what it runs on)
SYSTEMS = [
    ("Linux", "x86_64", "linux-x86_64", ".tar.gz", "", "glibc 2.17 or newer"),
    ("Windows", "x86_64", "windows-x86_64", ".zip", ".exe", "Windows 10 or newer"),
    ("macOS", "Apple Silicon", "macos-arm64", ".tar.gz", "", "tested on macOS 15"),
    ("macOS", "Intel", "macos-x86_64", ".tar.gz", "", "tested on macOS 15"),
]
LIMIT = 120_000  # GitHub refuses release texts above 125,000 characters


def section(tag: str) -> tuple[str, str]:
    """The version's part of the changelog: the text above its first `###`, and the rest."""
    text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    parts = re.split(r"^## (.+)$", text, flags=re.M)
    found = {title.split(" ")[0]: body for title, body in zip(parts[1::2], parts[2::2])}
    body = (found.get(tag) or "").strip() or (found.get("Unreleased") or "").strip()
    if not body:
        print(f"CHANGELOG.md says nothing about {tag}", file=sys.stderr)
    cut = re.search(r"^### ", body, re.M)
    return (body[: cut.start()].strip(), body[cut.start():].strip()) if cut else (body, "")


def link_commits(text: str) -> str:
    return re.sub(r"`([0-9a-f]{7})`", rf"[`\1`]({REPO}/commit/\1)", text)


def downloads(tag: str, dist: Path | None) -> str:
    def link(name: str, label: str) -> str:
        return f"[{label}]({REPO}/releases/download/{tag}/{name})"

    def size(name: str) -> str:
        return f" ({(dist / name).stat().st_size / 1e6:.0f}&nbsp;MB)" if dist else ""

    rows = []
    for system, cpu, target, archive, exe, needs in SYSTEMS:
        pack = f"sabrina-{target}{archive}"
        single = "&nbsp;· ".join(link(f"{p}-{target}{exe}", p.removeprefix("sabrina-")) for p in PROGRAMS)
        rows.append(f"| **{system}** {cpu} | **{link(pack, pack)}**{size(pack)} | {single} | {needs} |")
    return "\n".join([
        "## Downloads",
        "",
        "| System | All programs | Single programs | Runs on |",
        "|---|---|---|---|",
        *rows,
        "",
        "Unpack the archive and run `sabrina-query --classify ontology.owl --summary-only`. "
        "Every build uses profile-guided optimization (PGO).",
        "",
        "- **Python:** `pip install sabrina-reasoner` "
        "([sabrina-reasoner-python](https://github.com/TheHugoHypothesis/sabrina-reasoner-python)) "
        "brings its own copy of SABRINA.",
        "- **macOS** may block the programs after a download with the browser, because they are not notarized. "
        "Run `xattr -dr com.apple.quarantine <folder>` once.",
        "- **To check a download,** compare it with "
        f"{link('checksums.txt', 'checksums.txt')} (SHA-256), or run "
        "`gh attestation verify <file> --repo TheHugoHypothesis/sabrina-reasoner`.",
    ])


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("tag")
    ap.add_argument("--dist", type=Path)
    a = ap.parse_args()
    tag = "v" + a.tag.removeprefix("v")
    new, changes = section(tag)
    guide = f"[Command-line guide]({REPO}/blob/{tag}/CLI_USAGE.md) · [Changelog]({REPO}/blob/{tag}/CHANGELOG.md)"
    text = "\n\n".join(p for p in ("## What is new" if new else "", link_commits(new), downloads(tag, a.dist)) if p)
    folded = f"<details>\n<summary><b>All changes</b></summary>\n\n{link_commits(changes)}\n\n</details>"
    if changes and len(text) + len(folded) + len(guide) < LIMIT:
        text += "\n\n" + folded
    print(text + "\n\n" + guide)
    return 0


if __name__ == "__main__":
    sys.exit(main())
