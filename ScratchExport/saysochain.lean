import IncompletenessReal

-- 0 & 1 = 1  (1 read as its radial outcome |1|)
theorem step1 : resourceConjunction .nullifiedZero (.positive 1) = .superposed 1 := by decide
theorem step1' : resourceConjunction .nullifiedZero (.superposed 1) = .superposed 1 := by decide

-- 1 = |1|
theorem step2 : repeatedUnitRadialOutcomes 1 = [.superposed 1] := by decide
theorem step2scope : neutralUnitOutcomeMembers 1 = [.negative 1, .superposed 1, .positive 1] := by
  decide

-- |1| & |1| = |2| (out) | 0 (inv)
theorem step3 : repeatedUnitRadialOutcomes 2 = [.superposed 2, .nullifiedZero] := by decide
theorem step3b : resourceConjunction (.superposed 1) (.superposed 1) = .superposed 2 := by decide

-- ~(|x| = y(inv))
theorem step4 (x y : Nat) : OperationalValue.superposed x ≠ OperationalValue.negative y := by
  intro h; cases h

-- Therefore ~(0 & 1 = inv1), and for every magnitude.
theorem concl (m n : Nat) :
    resourceConjunction .nullifiedZero (.positive m) ≠ OperationalValue.negative n := by
  intro h
  have : resourceConjunction .nullifiedZero (.positive m) = .superposed 1 := rfl
  rw [this] at h
  cases h

theorem concl1 : resourceConjunction .nullifiedZero (.positive 1) ≠ OperationalValue.negative 1 :=
  concl 1 1

-- The scope reading puts -1 among the members of 1.
theorem neg_in_scope : OperationalValue.negative 1 ∈ neutralUnitOutcomeMembers 1 := by decide

#print axioms concl
