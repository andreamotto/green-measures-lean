import Lean
import Lean.Replay

open Lean

/-- Reload the dependencies only. Submit the new safe declarations in Green.olean
to Lean's kernel again. Reject new axioms. Count compiler auxiliaries excluded by Lean replay. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData (← findOLean `Green)
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut excluded := 0
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      IO.println s!"Excluded by Lean replay {c.name}"
      excluded := excluded + 1
      continue
    match c with
    | .axiomInfo _ => throw (IO.userError s!"Axiom declaration {c.name}")
    | .thmInfo _ => proofs := proofs + 1
    | _ => pure ()
    cs := cs.insert c.name c
  let env ← importModules data.imports {} (trustLevel := 0)
  let checked ← env.replay cs
  let (_, report) := ((cs.toList.forM (fun p => CollectAxioms.collect p.1)).run checked).run {}
  IO.println s!"Axioms used across all replayed declarations {report.axioms}"
  for n in report.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throw (IO.userError s!"Unexpected axiom {n}")
  IO.println s!"Kernel replay passed for Green.olean ({cs.size} declarations including {proofs} theorem entries, counting generated auxiliaries). Excluded {excluded} compiler entries."
