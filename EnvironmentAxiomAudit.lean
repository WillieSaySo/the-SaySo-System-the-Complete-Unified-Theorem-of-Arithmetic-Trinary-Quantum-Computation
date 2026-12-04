import Lean
import Main

open Lean Elab Command

elab "audit_project_axioms" : command => do
  let baseEnvironment <- importModules #[{ module := `Lean }] {}
  let projectEnvironment <- getEnv
  let projectDeclarations := projectEnvironment.constants.fold (init := #[]) fun declarations name _ =>
    if baseEnvironment.constants.contains name then
      declarations
    else
      declarations.push name
  logInfo m!"Auditing {projectDeclarations.size} declarations introduced after importing Lean."
  let dependencies <- projectDeclarations.foldlM (init := #[]) fun findings name => do
    let axioms <- collectAxioms name
    if axioms.isEmpty then
      pure findings
    else
      pure (findings.push (name, axioms))
  if dependencies.isEmpty then
    throwError m!"Whole-build axiom audit passed after scanning {projectDeclarations.size} project declarations."
  else
    throwError m!"Whole-build axiom audit failed: {dependencies}"

elab "audit_least_radials_axioms" : command => do
  let axioms <- collectAxioms `least_radials_are_within_neutral_scope
  if axioms.isEmpty then
    logInfo "least_radials_are_within_neutral_scope is axiom-free."
  else
    throwError m!"least_radials_are_within_neutral_scope depends on: {axioms}"

audit_least_radials_axioms
audit_project_axioms
