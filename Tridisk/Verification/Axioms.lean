import Tridisk
import Lean.Util.CollectAxioms

/-! Audit theorem dependencies in the kernel environment. Compiler-generated
implementation declarations are not themselves mathematical statements. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let statements := env.constants.toList.filterMap fun (name, info) =>
    let visible := (privateToUserName? name).getD name
    if (`Tridisk).isPrefixOf visible then
      match info with
      | .thmInfo _ | .axiomInfo _ => some name
      | _ => none
    else none
  if statements.isEmpty then throwError "No project statements were audited"
  let (_, audit) := ((statements.forM CollectAxioms.collect).run env).run {}
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for name in audit.axioms do
    unless permitted.contains name do
      throwError "Project statements depend on unapproved axiom {name}"
  logInfo m!"Checked axiom dependencies of {statements.length} project statements."
