import IncompletenessReal

-- -0 and +0 are not valid radial vector counts in the project's own definition.
theorem neg_zero_not_valid : ¬ hasRadialVectorValue (.negative 0) := fun h => Nat.lt_irrefl 0 h
theorem pos_zero_not_valid : ¬ hasRadialVectorValue (.positive 0) := fun h => Nat.lt_irrefl 0 h
theorem directed_valid_iff (m : Nat) :
    (hasRadialVectorValue (.negative m) ∧ hasRadialVectorValue (.positive m)) ↔ 0 < m :=
  ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

def geClaim (x : Nat) : Prop := (-(x : Int)) ≥ 0 ∧ 0 ≥ (x : Int)
def strictClaim (x : Nat) : Prop := (-(x : Int)) > 0 ∧ 0 > (x : Int)

-- On valid magnitudes (x > 0) both claims are false, so both negations are neutral, never terminal.
theorem both_claims_false_on_valid (x : Nat) (hx : 0 < x) : ¬ geClaim x ∧ ¬ strictClaim x := by
  unfold geClaim strictClaim
  constructor <;> intro h <;> omega

theorem negations_neutral_on_valid (x : Nat) (hx : 0 < x) :
    radialNegation (geClaim x) (isFalse (both_claims_false_on_valid x hx).1) = radialNeutralZero ∧
    radialNegation (strictClaim x) (isFalse (both_claims_false_on_valid x hx).2) = radialNeutralZero :=
  ⟨rfl, rfl⟩

-- Redundancy remains on valid magnitudes: the >=-negation is the nullified definition restated.
theorem ge_negation_is_nullified_on_valid (x : Nat) (hx : 0 < x) :
    ¬ geClaim x ↔ ((-(x : Int)) < 0 ∧ 0 < (x : Int)) := by
  unfold geClaim
  omega

-- In the project's radial order the >= chain equals the strict chain for every magnitude.
def RadialGE (a b : OperationalValue) : Prop := RadialGreater a b ∨ a = b
theorem ge_chain_same_as_strict (m : Nat) :
    (RadialGE (.negative m) radialNeutralZero ∧ RadialGE radialNeutralZero (.positive m)) ↔
      radialDescendingOrder m := by
  constructor
  · intro h
    rcases h.1 with g | e
    · cases g
    · cases e
  · intro h
    exact (reverse_radial_order_is_not_realizable m h).elim

#print axioms directed_valid_iff
#print axioms negations_neutral_on_valid
#print axioms ge_chain_same_as_strict
