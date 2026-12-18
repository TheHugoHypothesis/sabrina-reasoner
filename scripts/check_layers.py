#!/usr/bin/env python3
"""Enforce SABRINA's layered architecture on the Lean import graph (see ARCHITECTURE.md).

Layers (a module may import its own layer or lower ones, never a higher one):
  0 Observability   1 Logics, Semantics, Frontend   2 Calculi   3 Kernel
  4 Engines         5 Procedures   6 Strategy   7 Services   8 CLI

Additional rules: Observability imports nothing from Sabrina; no Sabrina module imports
SabrinaExamples (packages/sabrina/examples).
There is no allow-list: every upward import is an error.

Usage: check_layers.py
"""
from __future__ import annotations
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "packages" / "sabrina"

LAYERS = [  # (module prefix, layer, name)
    ("Sabrina.Observability", 0, "Observability"),
    ("Sabrina.Logics", 1, "Logics"),
    ("Sabrina.Semantics", 1, "Semantics"),
    ("Sabrina.Frontend", 1, "Frontend"),
    ("Sabrina.Calculi", 2, "Calculi"),
    ("Sabrina.Kernel", 3, "Kernel"),
    ("Sabrina.Engines", 4, "Engines"),
    ("Sabrina.Procedures", 5, "Procedures"),
    ("Sabrina.Strategy", 6, "Strategy"),
    ("Sabrina.Services", 7, "Services"),
    ("Sabrina.CLI", 8, "CLI"),
]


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
    errors = []
    edges = 0
    for m, imps in sorted(mods.items()):
        lm = layer(m)
        if lm is None:
            errors.append(f"{m}: module outside every layer (add it under a layer folder)")
            continue
        for i in imps:
            if i == "SabrinaExamples" or i.startswith("SabrinaExamples."):
                errors.append(f"{m} -> {i}: library code must not import examples")
                continue
            if not i.startswith("Sabrina.") or i not in mods:
                continue
            li = layer(i)
            if li is None:
                continue
            edges += 1
            if lm[1] == "Observability":
                errors.append(f"{m} -> {i}: Observability must not import Sabrina modules")
            elif li[0] > lm[0]:
                errors.append(f"UPWARD {m} ({lm[1]}) -> {i} ({li[1]})")
    print(f"modules={len(mods)} imports={edges} errors={len(errors)}")
    for e in errors:
        print(e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
