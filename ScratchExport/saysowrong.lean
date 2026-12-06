import IncompletenessReal

-- 1 & 1 with a wrong result 3: the unified atom still derives and interprets it.
theorem wrong_result_prov :
    PROVSaySo (.radialDerivable (.numeral 1) (.numeral 1) (.numeral 3)) :=
  PROVSaySo_of_derivation (.radialValidity _ _ _)

theorem wrong_result_true (e : Nat → Neutral) :
    saySoInterprets e (.radialDerivable (.numeral 1) (.numeral 1) (.numeral 3)) :=
  say_so_derivation_sound e wrong_result_prov

-- The equation-level decision does distinguish them.
theorem right_vs_wrong : ¬ (completedRadialEquationWorldResult 1 1 =
    completedRadialEquationWorldResult 1 2) := by
  decide

#print axioms wrong_result_prov
