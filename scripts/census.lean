-- Every theorem about the guard may rest only on Lean's standard axioms: no sorry, no native_decide, no new axiom.
import FalconGuardLean.Proofs
import Lean
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, info) in env.constants.toList do
    if (`FalconGuardLean.Proofs).isPrefixOf n then
      if let .thmInfo _ := info then
        count := count + 1
        let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
        if !extra.isEmpty then throwError s!"{n} depends on {extra}"
  IO.println s!"axiom census: {count} theorems, only propext, Classical.choice, Quot.sound"
