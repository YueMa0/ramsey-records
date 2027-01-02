import Lean
open Lean

/-! Reads the compiled modules given as arguments with all their private parts: no constant of them is an axiom, and none
uses `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler`. -/
def main (ms : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let bad := [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]
  let mut n := 0
  let mut t := 0
  let mut wrong := 0
  for m in ms do
    let f ← findOLean m.toName
    let parts := #[f, f.addExtension "server", f.addExtension "private"]
    let r ← readModuleDataParts parts
    let some (d, _) := r.back? | throw (IO.userError "no data")   -- the private part holds every constant with its body
    for c in d.constants do
      n := n + 1
      if c matches .thmInfo _ then t := t + 1
      if c.isAxiom || bad.any (c.getUsedConstantsAsSet.contains ·) then
        IO.println s!"{m}: {c.name}"; wrong := wrong + 1
  IO.println s!"{ms.length} modules, {n} constants ({t} of them theorems), {wrong} not allowed"
  return if wrong = 0 then 0 else 1
