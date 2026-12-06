import IncompletenessReal

def one_eq_inv1 : UnifiedRadialSyntax := .equality (.numeral 1) (.radial (.inverse .unit))
def one_eq_zero : UnifiedRadialSyntax := .equality (.numeral 1) (.numeral 0)

theorem one_eq_inv1_true (e : Nat → Neutral) : saySoInterprets e one_eq_inv1 :=
  .equality e _ _ (Or.inl rfl)

theorem not_one_eq_inv1_refuted (e : Nat → Neutral) :
    saySoRefutes e (.negation one_eq_inv1) := .negation e _ (one_eq_inv1_true e)

theorem not_one_eq_inv1_not_true (e : Nat → Neutral) :
    ¬ saySoInterprets e (.negation one_eq_inv1) :=
  fun h => excl_dummy e h
where
  excl_dummy (e : Nat → Neutral) (h : saySoInterprets e (.negation one_eq_inv1)) : False := by
    cases h with
    | negation _ _ r =>
      cases r with
      | equality _ _ _ n => exact n (Or.inl rfl)

theorem not_one_eq_zero_true (e : Nat → Neutral) :
    saySoInterprets e (.negation one_eq_zero) := by
  refine .negation e _ (.equality e _ _ ?_)
  intro h
  rcases h with h | h <;>
  · have := congrArg (fun q => q.unitRadials.length) h
    simp [unifiedTermQuantity, completeRadialExpressionOf, instantiateUnit,
      unitRadialIterations, radialQuantityOfMagnitude, neutralUnits,
      radialQuantityMagnitude, unitCount] at this

theorem not_one_eq_zero_not_prov : ¬ PROVSaySo (.negation one_eq_zero) :=
  fun h => say_so_derivable_shape_is_not_negation _ (say_so_derivation_has_shape h.1)

#print axioms not_one_eq_zero_true
#print axioms not_one_eq_inv1_not_true
