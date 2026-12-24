-- Asked of Lean on 21 December 2026: what does a checked proof term hold?
-- (Response 151; MIT License; Grimm Oracular Δαίμων.)
import Lean
namespace H
theorem same (h : 1 = 1) : True := trivial
end H
theorem usesHave : True := by
  have _h := @H.same
  trivial
theorem usesTry : True := by
  try exact H.same rfl
theorem viaSimp (a : Nat) : a + 0 = a := by simp only [Nat.add_zero, Nat.mul_one]
theorem afterNoGoals : True := by
  trivial <;> exact H.same rfl
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [`usesHave, `usesTry, `viaSimp, `afterNoGoals] do
    let some ci := env.find? n | throwError "no"
    match ci with
    | .thmInfo v => IO.println s!"{n}: constants in its checked term: {v.value.getUsedConstants}"
    | _ => pure ()
