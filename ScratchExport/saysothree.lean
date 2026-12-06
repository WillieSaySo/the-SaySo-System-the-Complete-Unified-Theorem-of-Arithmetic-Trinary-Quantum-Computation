import IncompletenessReal

theorem three_outside_scope_of_one_and_one :
    ¬ withinGreaterNeutralScope (outboundInverseComparisonTotal 1 1) (.positive 3) := by
  unfold withinGreaterNeutralScope outboundInverseComparisonTotal composedUnitCount
  decide

theorem two_inside_scope : withinGreaterNeutralScope (outboundInverseComparisonTotal 1 1) (.positive 2) := by
  unfold withinGreaterNeutralScope outboundInverseComparisonTotal composedUnitCount
  decide

theorem one_and_one_is_not_three :
    ¬ radialEquationHasCompletedWorldResult 1 1 (completedRadialEquationWorldResult 1 2) := by
  unfold radialEquationHasCompletedWorldResult
  decide

theorem one_and_one_is_two :
    radialEquationHasCompletedWorldResult 1 1 (completedRadialEquationWorldResult 1 1) := by
  unfold radialEquationHasCompletedWorldResult
  decide

#print axioms one_and_one_is_not_three
