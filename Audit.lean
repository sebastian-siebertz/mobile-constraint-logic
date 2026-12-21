import Mobile
import Lean

/-!
Check transitive dependencies in the compiled environment, including
definitions. Prohibit extra axioms even when no headline theorem uses them.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut thms : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Mobile).isPrefixOf mod do continue
    if info.isUnsafe then continue
    checked := checked + 1
    if info.isTheorem then thms := thms + 1
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError m!"{name} relies on forbidden axiom {ax}"
  if thms == 0 then throwError "No theorems found"
  logInfo m!"Audited {checked} declarations, including {thms} theorem declarations."
