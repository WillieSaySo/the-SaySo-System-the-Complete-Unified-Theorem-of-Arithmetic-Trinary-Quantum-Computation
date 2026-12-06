-- The account biconditional with & on the right: L iff (C & L).
-- L is the equation plus the tautological axioms; C is the evaluation statement Theta = scope-then-particularization.

-- Solutions of X iff (C and X) are exactly the sentences that imply C.
theorem fixed_point_family (C X : Prop) : (X ↔ (C ∧ X)) ↔ (X → C) :=
  ⟨fun h x => ((h.mp x)).1, fun h => ⟨fun x => ⟨h x, x⟩, fun cx => cx.2⟩⟩

-- With the account theorem E iff C and true axioms T, the sentence L = E and T satisfies it.
theorem account_fixed_point_holds (E T C : Prop) (hE : E ↔ C) (hT : T) :
    (E ∧ T) ↔ (C ∧ (E ∧ T)) :=
  (fixed_point_family C (E ∧ T)).mpr (fun l => hE.mp l.1)

-- It is a theorem about the account, not a self-referential constraint: every sentence below C is also a solution.
theorem false_is_a_solution (C : Prop) : (False ↔ (C ∧ False)) :=
  ⟨False.elim, fun h => h.2⟩

theorem C_itself_is_a_solution (C : Prop) (hC : C) : (C ↔ (C ∧ C)) :=
  ⟨fun c => ⟨c, c⟩, fun h => h.1⟩

-- The Goedel-form fixed point G iff not P(G), for any sound proof notion P, stays compatible with it:
-- the biconditional puts no constraint on G once C holds.
theorem no_constraint_on_any_sentence (C G : Prop) (hC : C) : (G ↔ (C ∧ G)) :=
  ⟨fun g => ⟨hC, g⟩, fun h => h.2⟩

-- So the diagonal conclusion is unaffected: a sound P with G iff not P(G) still gives G and not P(G).
theorem diagonal_unaffected (C G P : Prop) (hC : C) (hsound : P → G) (hfix : G ↔ ¬ P) :
    (G ↔ (C ∧ G)) ∧ G ∧ ¬ P := by
  have hp : ¬ P := fun p => (hfix.mp (hsound p)) p
  exact ⟨no_constraint_on_any_sentence C G hC, hfix.mpr hp, hp⟩

-- It would constrain only if C were provability of L: then it says L implies Prov(L).
theorem with_provability_in_place_of_C (Prov L : Prop) :
    (L ↔ (Prov ∧ L)) ↔ (L → Prov) :=
  fixed_point_family Prov L
