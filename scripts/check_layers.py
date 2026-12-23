#!/usr/bin/env python3
"""Enforce SABRINA's layered architecture on the Lean import graph (see ARCHITECTURE.md).

Layers (a module may import its own layer or lower ones, never a higher one):
  0 Observability   1 Logics, Semantics, Frontend   2 Calculi   3 Kernel
  4 Engines         5 Procedures   6 Strategy   7 Services   8 CLI

Additional rules: Observability imports nothing from Sabrina; no Sabrina module imports
SabrinaExamples (packages/sabrina/examples).
There is no allow-list: every upward import is an error.

Proofs live in packages/sabrina/Proofs, in the same folders and layers as the code they are about.
Code may import a proof module only when it is in PROOF_CARRYING: its definitions use theorems from
there (to end a recursion, or to return a result together with its proof). Every proof module is
imported by Proofs.lean, so the default build checks it.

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


# Code whose definitions use proofs, so it imports proof modules. Keep this list short.
PROOF_CARRYING: set[str] = {
    "Sabrina.CLI.DataQuery",
    "Sabrina.CLI.Decide",
    "Sabrina.CLI.LiveRoutes",
    "Sabrina.CLI.OFNQuery",
    "Sabrina.CLI.Routes",
    "Sabrina.CLI.SROIQDQuery",
    "Sabrina.CLI.SessionMain",
    "Sabrina.Calculi.Saturation.RoleAuto",
    "Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness",
    "Sabrina.Calculi.Tableau.SROIQD.Model",
    "Sabrina.Calculi.Tableau.SROIQD.Search.MergeAndNext",
    "Sabrina.Calculi.Tableau.SROIQD.Search.Propose",
    "Sabrina.Calculi.Tableau.SROIQD.Search.Transitions",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.Acyclic",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.BuiltInDataProps",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.DataCSP",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.DataRangeExact",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.ForestUnraveling",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RegularOWL2DLDecision",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RegularObjectDecision",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RegularWords",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQDecidable",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQDecidable",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Initial",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Merge",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Decide",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Rules",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.StringFacets",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleAxioms",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleRestrictions",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Forward",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse",
    "Sabrina.Frontend.Preprocess.Normalize",
    "Sabrina.Kernel.LocalModelCheck.Checker",
    "Sabrina.Kernel.LocalModelCheck.Soundness",
    "Sabrina.Kernel.SaturationCompleteness.UnravelDomain",
    "Sabrina.Logics.ALC.RoleTheory",
    "Sabrina.Logics.Graded.Steps",
    "Sabrina.Logics.RoleChains.RankedCompiler",
    "Sabrina.Logics.RoleChains.SimpleRoles",
    "Sabrina.Logics.RoleChains.TransitiveSearch",
    "Sabrina.Semantics.Data.DataRanges",
    "Sabrina.Semantics.Data.Datatypes",
    "Sabrina.Semantics.Data.Datatypes.RealDatatype",
    "Sabrina.Semantics.OWL2.RealTransfer",
    "Sabrina.Semantics.Rules.DataRelabel",
    "Sabrina.Services.ABox.AssertionFill",
    "Sabrina.Services.ABox.Materialize",
    "Sabrina.Services.ABox.MaterializeCertify",
    "Sabrina.Services.ABox.OpenServices",
    "Sabrina.Services.Explain.RuleExplain",
    "Sabrina.Services.Rules.SWRLReduction.ConcreteComplete",
    "Sabrina.Services.Rules.SWRLReduction.DLSafeEncode",
    "Sabrina.Strategy.Pipeline.ClosureCheck",
}


def layer(mod: str):
    if mod.startswith("Proofs."):
        mod = "Sabrina" + mod[len("Proofs"):]
    for pre, n, name in LAYERS:
        if mod == pre or mod.startswith(pre + "."):
            return n, name
    return None


def modules() -> dict[str, list[str]]:
    out = {}
    for p in [q for root in ("Sabrina", "Proofs") for q in (SRC / root).rglob("*.lean")]:
        mod = ".".join(p.relative_to(SRC).with_suffix("").parts)
        imps = [l.split()[1] for l in p.read_text(encoding="utf-8").splitlines() if l.startswith("import ")]
        out[mod] = imps
    return out


def main() -> int:
    mods = modules()
    errors = []
    edges = 0
    carrying: set[str] = set()
    for m, imps in sorted(mods.items()):
        lm = layer(m)
        if lm is None:
            errors.append(f"{m}: module outside every layer (add it under a layer folder)")
            continue
        for i in imps:
            if i == "SabrinaExamples" or i.startswith("SabrinaExamples."):
                errors.append(f"{m} -> {i}: library code must not import examples")
                continue
            if m.startswith("Sabrina.") and i.startswith("Proofs."):
                carrying.add(m)
                if m not in PROOF_CARRYING:
                    errors.append(f"{m} -> {i}: code imports proofs (add it to PROOF_CARRYING if its definitions need them)")
            if not i.startswith(("Sabrina.", "Proofs.")) or i not in mods:
                continue
            li = layer(i)
            if li is None:
                continue
            edges += 1
            if lm[1] == "Observability":
                errors.append(f"{m} -> {i}: Observability must not import Sabrina modules")
            elif li[0] > lm[0]:
                errors.append(f"UPWARD {m} ({lm[1]}) -> {i} ({li[1]})")
    for m in sorted(PROOF_CARRYING - carrying):
        errors.append(f"{m}: in PROOF_CARRYING but imports no proofs (remove it from the list)")
    root = {l.split()[1] for l in (SRC / "Proofs.lean").read_text(encoding="utf-8").splitlines() if l.startswith("import ")}
    for m in sorted(m for m in mods if m.startswith("Proofs.") and m not in root):
        errors.append(f"{m}: not imported by Proofs.lean")
    print(f"modules={len(mods)} proof_carrying={len(carrying)} imports={edges} errors={len(errors)}")
    for e in errors:
        print(e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
