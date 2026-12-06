import IncompletenessReal

-- Like with like, as the project computes it.
theorem like_with_like :
    resourceConjunction .nullifiedZero .nullifiedZero = .superposed 1 ∧
      resourceConjunction .voidedZero .voidedZero = .superposed 1 := by
  decide

-- Value-level 0 & 0 versus the magnitude-level total.
theorem zero_total : composedUnitCount 0 0 = 0 := by
  simp [composedUnitCount, conjoinRadialUnits, neutralUnits, unitCount]

-- Error-identifying: the project's radialNegation returns terminal only when the negated claim is realized.
def geClaim (x : Nat) : Prop := (-(x : Int)) ≥ 0 ∧ 0 ≥ (x : Int)
instance (x : Nat) : Decidable (geClaim x) := by unfold geClaim; infer_instance

def strictClaim (x : Nat) : Prop := (-(x : Int)) > 0 ∧ 0 > (x : Int)
instance (x : Nat) : Decidable (strictClaim x) := by unfold strictClaim; infer_instance

theorem ge_negation_at_zero_is_terminal :
    radialNegation (geClaim 0) inferInstance = .terminalZero := by decide

theorem ge_negation_at_positive_is_neutral :
    radialNegation (geClaim 3) inferInstance = radialNeutralZero := by decide

theorem strict_negation_never_terminal (x : Nat) :
    radialNegation (strictClaim x) (isFalse (by unfold strictClaim; omega)) = radialNeutralZero := rfl

theorem strict_negation_at_zero_is_neutral :
    radialNegation (strictClaim 0) inferInstance = radialNeutralZero := by decide

-- The project's own radial order: the voided definition is never terminal.
theorem project_voided_not_terminal (m : Nat) :
    radialNegation (radialDescendingOrder m)
      (isFalse (reverse_radial_order_is_not_realizable m)) ≠ .terminalZero := by
  rw [radial_negation_of_reverse_order_is_neutral]
  decide

#print axioms ge_negation_at_zero_is_terminal
#print axioms project_voided_not_terminal
