import IncompletenessReal

-- Layer 2: negation of an equation with a wrong result evaluates true.
#eval radialConjunctionResult (.neutral 0) (.neutral 1)
#eval radialConjunctionResult (.neutral 1) (.neutral 1)
#eval evaluateRadialProvFormula (.conjunctionEquation (.neutral 0) (.neutral 1) (.directed .negative 1))
#eval evaluateRadialProvFormula (.negation (.conjunctionEquation (.neutral 0) (.neutral 1) (.directed .negative 1)))
#eval evaluateRadialProvFormula (.negation (.conjunctionEquation (.neutral 1) (.neutral 1) (.neutral 0)))

-- Unified layer: ¬(1 = 0) is true but has no derivation.
theorem neg10_true (e : Nat → Neutral) :
    saySoInterprets e (.negation (.equality (.numeral 1) (.numeral 0))) :=
  .negation e _ (.equality e _ _ (by
    intro h
    rcases h with h | h <;>
      simp [unifiedTermQuantity, radialQuantityOfMagnitude, instantiateUnit,
        unitRadialIterations, radialQuantityMagnitude, neutralUnits, unitCount] at h))

theorem neg10_not_prov : ¬ PROVSaySo (.negation (.equality (.numeral 1) (.numeral 0))) :=
  fun h => say_so_derivable_shape_is_not_negation _ (say_so_derivation_has_shape h.1)

-- Unified layer: equality compares magnitudes only, so 1 = inv 1 is true there.
theorem one_eq_inv_one (e : Nat → Neutral) :
    saySoInterprets e (.equality (.radial .unit) (.radial (.inverse .unit))) :=
  .equality e _ _ (Or.inl rfl)

theorem not_one_eq_inv_one_refuted (e : Nat → Neutral) :
    saySoRefutes e (.negation (.equality (.radial .unit) (.radial (.inverse .unit)))) :=
  .negation e _ (one_eq_inv_one e)

-- Unified layer: the polarity of a directed expression is erased.
theorem neg_one_true (e : Nat → Neutral) :
    saySoInterprets e (.radialExpression (.directed .negative 1)) :=
  .radialExpression e _ rfl

theorem pos_one_true (e : Nat → Neutral) :
    saySoInterprets e (.radialExpression (.directed .positive 1)) :=
  .radialExpression e _ rfl

#print axioms neg10_true
