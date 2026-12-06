import IncompletenessReal

-- Numeric reading (magnitudes x : Nat, directed values -x and +x as integers).
theorem strict_voided_always (x : Nat) : ¬ ((-(x : Int)) > 0 ∧ 0 > (x : Int)) := by omega

theorem strict_voided_at_zero : ¬ ((-(0 : Int)) > 0 ∧ 0 > (0 : Int)) := by omega

theorem ge_voided_iff_nullified (x : Nat) :
    ¬ ((-(x : Int)) ≥ 0 ∧ 0 ≥ (x : Int)) ↔ ((-(x : Int)) < 0 ∧ 0 < (x : Int)) := by omega

theorem ge_voided_fails_at_zero : ¬ ¬ ((-(0 : Int)) ≥ 0 ∧ 0 ≥ (0 : Int)) := by omega

-- The project's radial order: steps negative -> neutral zero -> positive, with distinct values.
def RadialGE (a b : OperationalValue) : Prop := RadialGreater a b ∨ a = b

theorem ge_chain_is_false (m : Nat) :
    ¬ (RadialGE (.negative m) radialNeutralZero ∧ RadialGE radialNeutralZero (.positive m)) := by
  intro h
  rcases h.1 with g | e
  · cases g
  · cases e

theorem ge_chain_iff_strict (m : Nat) :
    (RadialGE (.negative m) radialNeutralZero ∧ RadialGE radialNeutralZero (.positive m)) ↔
      radialDescendingOrder m :=
  ⟨fun h => (ge_chain_is_false m h).elim, fun h => (reverse_radial_order_is_not_realizable m h).elim⟩

theorem voided_sense_same_with_ge (m : Nat) :
    ¬ (RadialGE (.negative m) radialNeutralZero ∧ RadialGE radialNeutralZero (.positive m)) ↔
      voidedZeroSense m :=
  ⟨fun _ => reverse_radial_order_is_not_realizable m, fun _ => ge_chain_is_false m⟩

theorem zero_not_equal_directed (m : Nat) :
    OperationalValue.negative m ≠ radialNeutralZero ∧ radialNeutralZero ≠ OperationalValue.positive m := by
  constructor <;> intro h <;> cases h

-- Distinct senses matter downstream: nullified and voided combine to terminal, like-with-like to |1|.
theorem sense_distinction :
    resourceConjunction .nullifiedZero .voidedZero = .terminalZero ∧
      resourceConjunction .nullifiedZero .nullifiedZero = .superposed 1 ∧
      resourceConjunction .voidedZero .voidedZero = .superposed 1 := by
  decide

#print axioms strict_voided_always
#print axioms ge_chain_iff_strict
#print axioms sense_distinction
