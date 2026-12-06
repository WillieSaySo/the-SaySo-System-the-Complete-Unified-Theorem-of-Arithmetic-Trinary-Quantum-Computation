import IncompletenessReal

-- Layer 2: consistency instance is true by evaluation, because `provable` is transparent.
theorem con_instance (l r res : RadialExpression) (h : res ≠ radialConjunctionResult l r) :
    evaluateRadialProvFormula
      (.negation (.provable (.conjunctionEquation l r res))) = true := by
  simp [evaluateRadialProvFormula, h]

theorem provable_is_transparent (f : RadialProvFormula) :
    evaluateRadialProvFormula (.provable f) = evaluateRadialProvFormula f := rfl

-- Layer 3: the project's derivation-based predicate is sound, so a derived falsity is impossible.
theorem layer3_con (f : UnifiedRadialSyntax) (e : Nat → Neutral) :
    PROVSaySo f → saySoInterprets e f := say_so_derivation_sound e

theorem layer3_no_falsity : ¬ PROVSaySo .falsity := by
  intro h
  have s := say_so_derivation_has_shape h.1
  nomatch s

#print axioms con_instance
#print axioms layer3_no_falsity
