#!/usr/bin/env python3
"""Enforce SABRINA's layered architecture on the Lean import graph (see ARCHITECTURE.md).

Layers (a module may import its own layer or lower ones):
  0 Observability   1 Logics, Semantics, Frontend   2 Kernel   3 Engines
  4 Procedures      5 Strategy                       6 Services   7 CLI

Hard rules (never allow-listed):
  * Kernel never imports untrusted engines (Engines.Coupled), Procedures, Strategy, Services, or CLI.
  * Observability imports nothing from Sabrina.
Upward imports that predate the restructure are listed in scripts/layer_allowlist.txt.
The allow-list may only shrink: an entry that no longer occurs is reported as stale.

Usage: check_layers.py [--update-allowlist]
"""
from __future__ import annotations
import os, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "packages" / "sabrina"
ALLOW = ROOT / "scripts" / "layer_allowlist.txt"

LAYERS = [  # (module prefix, layer, name)
    ("Sabrina.Observability", 0, "Observability"),
    ("Sabrina.Logics", 1, "Logics"),
    ("Sabrina.Semantics", 1, "Semantics"),
    ("Sabrina.Frontend", 1, "Frontend"),
    ("Sabrina.Kernel", 2, "Kernel"),
    ("Sabrina.Engines", 3, "Engines"),
    ("Sabrina.Procedures", 4, "Procedures"),
    ("Sabrina.Strategy", 5, "Strategy"),
    ("Sabrina.Services", 6, "Services"),
    ("Sabrina.CLI", 7, "CLI"),
]
UNTRUSTED = ("Sabrina.Engines.Coupled",)


def layer(mod: str):
    for pre, n, name in LAYERS:
        if mod == pre or mod.startswith(pre + "."):
            return n, name
    return None


def modules() -> dict[str, list[str]]:
    out = {}
    for p in (SRC / "Sabrina").rglob("*.lean"):
        mod = ".".join(p.relative_to(SRC).with_suffix("").parts)
        imps = [l.split()[1] for l in p.read_text(encoding="utf-8").splitlines() if l.startswith("import ")]
        out[mod] = imps
    return out


def main() -> int:
    mods = modules()
    errors, upward = [], set()
    for m, imps in sorted(mods.items()):
        lm = layer(m)
        if lm is None:
            errors.append(f"{m}: module outside every layer (add it under a layer folder)")
            continue
        for i in imps:
            if not i.startswith("Sabrina.") or i not in mods:
                continue
            li = layer(i)
            if li is None:
                continue
            if lm[1] == "Observability":
                errors.append(f"HARD {m} -> {i}: Observability must not import Sabrina modules")
            elif lm[1] == "Kernel" and (i.startswith(UNTRUSTED) or li[1] in ("Procedures", "Strategy", "Services", "CLI")):
                errors.append(f"HARD {m} -> {i}: the Kernel must not import untrusted engines, Procedures, Strategy, Services or CLI")
            elif li[0] > lm[0]:
                upward.add(f"{m} -> {i}")
    allow = set()
    if ALLOW.exists():
        allow = {l.strip() for l in ALLOW.read_text().splitlines() if l.strip() and not l.startswith("#")}
    if "--update-allowlist" in sys.argv:
        new = sorted(upward & allow) if allow else sorted(upward)
        ALLOW.write_text("# Upward imports that predate the layered structure. This list may only shrink.\n"
                         + "".join(e + "\n" for e in new))
        allow = set(new)
    for e in sorted(upward - allow):
        errors.append(f"UPWARD {e} (lower layers must not import higher ones)")
    stale = sorted(allow - upward)
    for e in stale:
        print(f"note: stale allow-list entry (remove it): {e}")
    print(f"modules={len(mods)} upward(allow-listed)={len(upward & allow)} errors={len(errors)}")
    for e in errors:
        print(e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
