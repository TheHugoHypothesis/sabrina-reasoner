#!/usr/bin/env python3
"""Theorem-level trust boundary check (ARCHITECTURE.md, "Import rules").

`check_layers.py` checks imports. This script checks proofs. For every headline theorem of the
axiom audit (`verify_axioms.py`) and every theorem declared in a `Sabrina.Kernel` or `Proofs.Kernel` module it walks
the constants reachable through

  * the statement (type) of every constant reached, and
  * the proof (value) of every theorem reached,

treating definitions as opaque (their bodies are not followed). It fails if any theorem declared
in a certified-engine module (`Sabrina.Engines.Coupled.*`) is reached, including the equation lemmas
Lean generates when a proof unfolds an engine definition.

So a passing run means no correctness proof reasons about what an untrusted engine computes.
Engines may still appear in a statement as the producer of a certificate: the proofs only rely on
the Kernel checker accepting it.

Second check: the transitive closure of every Kernel theorem, definitions included, contains no
constant from an Engines, Procedures, Strategy, Services or CLI module (the Kernel builds only on
Semantics, Frontend and the proved Calculi).

Third check: in the CLI only `Claim.lean` writes the JSON fields `verdict` and `lean_verified`
(`Response.lean` filters them), so every printed label comes from a `Proved` claim.

Limitation: definitional unfolding by `rfl`/`decide` leaves no constant behind, so it cannot be
seen; such proofs would still have to name the engine definition in their statement.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from verify_axioms import HEADLINE_MODULES, HEADLINE_THEOREMS  # noqa: E402

def with_proofs(folders: list[str]) -> list[str]:
    """Module prefixes of some layers: the code and the proofs about it."""
    return [f"{root}.{f}" for root in ("Sabrina", "Proofs") for f in folders]


KERNEL_MODULES = with_proofs(["Kernel"])
CERTIFIED_ENGINE_MODULES = with_proofs(["Engines.Coupled", "Engines.Saturation"])
ABOVE_KERNEL_MODULES = with_proofs(["Engines", "Procedures", "Strategy", "Services", "CLI"])


def lean_names(xs) -> str:
    return ", ".join(f"`{x}" for x in xs)


def build_source() -> str:
    imports = "\n".join(f"import {m}" for m in ("Lean", *HEADLINE_MODULES))
    return f"""{imports}

open Lean Elab Command

private def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `_unknown

private def under (pres : List Name) (m : Name) : Bool := pres.any (·.isPrefixOf m)

/-- Multi-root walk. Follows the types of all constants, and values only where `followValue`
    says so. Returns, for each `bad` constant reached, the path from a root to it (via parents). -/
private def walk (env : Environment) (roots : List Name)
    (followValue : Name → ConstantInfo → Bool) (bad : Name → ConstantInfo → Bool) :
    Array (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {{}}
  let mut seen : NameSet := {{}}
  let mut stack : Array Name := roots.toArray
  let mut found : Array (List Name) := #[]
  let rootSet : NameSet := roots.foldl (·.insert ·) {{}}
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    if !rootSet.contains c && bad c ci then
      let mut path := [c]
      let mut cur := c
      for _ in [0:10000] do
        match parent[cur]? with
        | some p => path := p :: path; cur := p
        | none => break
      found := found.push path
      continue
    let mut next := ci.type.getUsedConstants
    if followValue c ci then
      if let some v := ci.value? (allowOpaque := true) then next := next ++ v.getUsedConstants
    for d in next do
      unless seen.contains d do
        unless parent.contains d do parent := parent.insert d c
        stack := stack.push d
  return found

run_cmd do
  let env ← getEnv
  let engines : List Name := [{lean_names(CERTIFIED_ENGINE_MODULES)}]
  let above : List Name := [{lean_names(ABOVE_KERNEL_MODULES)}]
  let headline : List Name := [{lean_names(HEADLINE_THEOREMS)}]
  let kernelThms : List Name := env.constants.fold (init := []) fun acc n ci =>
    match ci with
    | .thmInfo _ => if under [{lean_names(KERNEL_MODULES)}] (modOf env n) && !n.isInternal then n :: acc else acc
    | _ => acc
  let mut bad : Nat := 0
  for t in headline do
    unless env.contains t do
      logError m!"unknown declaration: {{t}}"
      bad := bad + 1
  let roots := (headline ++ kernelThms).filter env.contains
  let isThm := fun (ci : ConstantInfo) => match ci with | .thmInfo _ => true | _ => false
  -- Check 1: proofs never use a lemma about a certified engine.
  for path in walk env roots (fun _ ci => isThm ci)
      (fun c ci => isThm ci && under engines (modOf env c)) do
    logError m!"TRUST {{path.head!}} uses a lemma about a certified engine: {{\" -> \".intercalate (path.map toString)}}"
    bad := bad + 1
  -- Check 2: the full closure of Kernel theorems avoids certified engines and higher layers.
  for path in walk env kernelThms (fun _ _ => true) (fun c _ => under (engines ++ above) (modOf env c)) do
    logError m!"KERNEL {{path.head!}} depends on untrusted or higher-layer code: {{\" -> \".intercalate (path.map toString)}}"
    bad := bad + 1
  let checked := roots.length
  let kchecked := kernelThms.length
  logInfo m!"trust check: {{checked}} theorems (proof closure), {{kchecked}} Kernel theorems (full closure), {{bad}} violations"
"""


LABEL_FIELDS = re.compile(r'"(?:verdict|lean_verified|text_verified)"')
LABEL_WRITERS = {"Claim.lean", "Response.lean"}


def check_labels() -> list[str]:
    """CLI lines outside the claim modules that name a label field."""
    bad = []
    for f in sorted((ROOT / "packages/sabrina/Sabrina/CLI").rglob("*.lean")):
        if f.name in LABEL_WRITERS:
            continue
        for n, line in enumerate(f.read_text().splitlines(), 1):
            if LABEL_FIELDS.search(line):
                bad.append(f"LABEL {f.relative_to(ROOT)}:{n}: {line.strip()}")
    return bad


def main() -> int:
    if bad := check_labels():
        print("\n".join(bad))
        print("FAIL: print verdicts through `Sabrina.CLI.answer` or `Sabrina.CLI.decline`")
        return 1
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=build_source(), cwd=ROOT,
                          text=True, capture_output=True)
    out = (proc.stdout + proc.stderr).strip()
    lines = [l for l in out.splitlines() if l.strip()]
    for l in lines:
        if "error" in l or "trust check:" in l or "TRUST" in l or "KERNEL" in l:
            print(l)
    if proc.returncode != 0:
        print("FAIL: trust boundary violated (see above)")
        return 1
    print("OK: no correctness proof reasons about certified engines; Kernel closure is clean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
