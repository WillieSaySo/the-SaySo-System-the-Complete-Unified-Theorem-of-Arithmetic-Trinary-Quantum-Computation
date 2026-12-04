import IncompletenessReal.Basic

theorem explicit_list_head (value : OperationalValue) : value ∈ [value] := by
  exact List.Mem.head []

theorem explicit_decide_equality_true_iff
    (left right : CompletedRadialEquationWorldResult) :
    decide (left = right) = true ↔ left = right := by
  constructor
  · exact of_decide_eq_true
  · intro equality
    exact decide_eq_true equality

#print axioms explicit_list_head
#print axioms explicit_decide_equality_true_iff
#print axioms radial_equation_has_completed_world_result_iff
#print axioms parenthesis_corrected_equation_account_iff