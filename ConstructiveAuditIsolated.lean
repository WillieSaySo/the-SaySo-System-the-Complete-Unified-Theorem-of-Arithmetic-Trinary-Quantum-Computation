import IncompletenessReal.Basic

theorem isolated_list_head (value : OperationalValue) : value ∈ [value] := by
  exact List.Mem.head []

theorem isolated_decide_equality_true_iff
    (left right : CompletedRadialEquationWorldResult) :
    decide (left = right) = true ↔ left = right := by
  constructor
  · exact of_decide_eq_true
  · intro equality
    exact decide_eq_true equality

#print axioms isolated_list_head
#print axioms isolated_decide_equality_true_iff
#print axioms radial_equation_has_completed_world_result_iff
#print axioms parenthesis_corrected_equation_account_iff