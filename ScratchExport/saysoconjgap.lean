import IncompletenessReal

-- Conjunction of two refuted sentences: neither interpreted nor refuted in the project semantics.
theorem fal_and_fal_not_interpreted (e : Nat → Neutral) :
    ¬ saySoInterprets e (.conjunction .falsity .falsity) := by
  intro h
  cases h with
  | conjunction _ _ _ a _ => cases a

theorem fal_and_fal_not_refuted (e : Nat → Neutral) :
    ¬ saySoRefutes e (.conjunction .falsity .falsity) := by
  intro h
  cases h with
  | conjunctionLeft _ _ _ _ i => cases i
  | conjunctionRight _ _ _ i _ => cases i

-- Its negation is therefore also not interpreted (negation needs the body refuted).
theorem not_fal_and_fal_not_interpreted (e : Nat → Neutral) :
    ¬ saySoInterprets e (.negation (.conjunction .falsity .falsity)) := by
  intro h
  cases h with
  | negation _ _ r => exact fal_and_fal_not_refuted e r

-- Atoms, equality, negation of an atom: each is decided.
theorem atom_total_equality (e : Nat → Neutral) (l r : UnifiedRadialTerm) :
    saySoInterprets e (.equality l r) ∨ saySoRefutes e (.equality l r) := by
  by_cases h : saySoEquality (unifiedTermQuantity e l) (unifiedTermQuantity e r)
  · exact Or.inl (.equality e l r h)
  · exact Or.inr (.equality e l r h)

#print axioms fal_and_fal_not_refuted
#print axioms not_fal_and_fal_not_interpreted
