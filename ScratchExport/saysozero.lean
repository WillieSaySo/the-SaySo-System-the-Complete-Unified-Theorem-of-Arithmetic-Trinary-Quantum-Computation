import IncompletenessReal

-- Typed (directed-realization) order: `>=` adds only an equality that is never true.
def GEq (a b : OperationalValue) : Prop := RadialGreater a b ∨ a = b

def descendingWeak (m : Neutral) : Prop :=
  GEq (.negative m) radialNeutralZero ∧ GEq radialNeutralZero (.positive m)

theorem neg_ne_zero (m : Neutral) : (OperationalValue.negative m = radialNeutralZero) → False := by
  intro h
  simp [radialNeutralZero] at h

theorem zero_ne_pos (m : Neutral) : (radialNeutralZero = OperationalValue.positive m) → False := by
  intro h
  simp [radialNeutralZero] at h

theorem weak_iff_strict (m : Neutral) : descendingWeak m ↔ radialDescendingOrder m := by
  unfold descendingWeak radialDescendingOrder GEq
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.resolve_right (neg_ne_zero m), h2.resolve_right (zero_ne_pos m)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, Or.inl h2⟩

theorem weak_unrealizable (m : Neutral) : ¬ descendingWeak m :=
  fun h => reverse_radial_order_is_not_realizable m ((weak_iff_strict m).1 h)

-- Negating the ascending order instead would never be realized, for any magnitude.
theorem neg_ascending_never (m : Neutral) : ¬ ¬ radialAscendingOrder m :=
  fun h => h (radial_order_law m)

-- Numeric reading over integers.
theorem num_strict (x : Int) : ¬ (-x > 0 ∧ 0 > x) ↔ 0 ≤ x := by omega
theorem num_weak (x : Int) : ¬ (-x ≥ 0 ∧ 0 ≥ x) ↔ 0 < x := by omega
theorem num_nullified (x : Int) : (-x < 0 ∧ 0 < x) ↔ 0 < x := by omega
theorem num_neg_nullified (x : Int) : ¬ (-x < 0 ∧ 0 < x) ↔ x ≤ 0 := by omega
theorem num_strict_not_nullified (x : Int) :
    (¬ (-x > 0 ∧ 0 > x) ∧ ¬ (-x < 0 ∧ 0 < x)) ↔ x = 0 := by omega
theorem num_weak_is_nullified (x : Int) :
    ¬ (-x ≥ 0 ∧ 0 ≥ x) ↔ (-x < 0 ∧ 0 < x) := by omega

#print axioms weak_iff_strict
#print axioms neg_ascending_never
