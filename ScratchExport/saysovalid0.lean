import IncompletenessReal

-- Directed values need at least one unit: +0 and -0 are not radial vector counts.
theorem positive_zero_not_a_value : ¬ hasRadialVectorValue (.positive 0) := by
  unfold hasRadialVectorValue; omega

theorem negative_zero_not_a_value : ¬ hasRadialVectorValue (.negative 0) := by
  unfold hasRadialVectorValue; omega

theorem zero_sense_not_a_number : ¬ hasRadialVectorValue .nullifiedZero := by
  unfold hasRadialVectorValue; exact id

-- For valid magnitudes (x >= 1) both the strict and the non-strict claims are false, so neither yields terminal.
theorem valid_magnitudes_same (x : Nat) (hx : 0 < x) :
    ¬ ((-(x : Int)) > 0 ∧ 0 > (x : Int)) ∧ ¬ ((-(x : Int)) ≥ 0 ∧ 0 ≥ (x : Int)) := by
  constructor <;> omega

#print axioms valid_magnitudes_same
