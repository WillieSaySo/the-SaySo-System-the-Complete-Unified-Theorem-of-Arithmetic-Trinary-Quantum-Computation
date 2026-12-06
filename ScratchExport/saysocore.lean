import IncompletenessReal

inductive Tm where
  | val (v : OperationalValue)
  | conj (a b : Tm)

def ev : Tm → OperationalValue
  | .val v => v
  | .conj a b => resourceConjunction (ev a) (ev b)

inductive Fm where
  | eq (a b : Tm)
  | neg (f : Fm)
  | and (f g : Fm)
  | all (n : Nat) (body : Nat → Fm)
  | ex (n : Nat) (body : Nat → Fm)

def Tr : Fm → Prop
  | .eq a b => ev a = ev b
  | .neg f => ¬ Tr f
  | .and f g => Tr f ∧ Tr g
  | .all n body => ∀ k, k < n → Tr (body k)
  | .ex n body => ∃ k, k < n ∧ Tr (body k)

mutual
inductive Der : Fm → Prop
  | eq {a b : Tm} : ev a = ev b → Der (.eq a b)
  | neg {f : Fm} : Ref f → Der (.neg f)
  | and {f g : Fm} : Der f → Der g → Der (.and f g)
  | all {n : Nat} {body : Nat → Fm} : (∀ k, k < n → Der (body k)) → Der (.all n body)
  | ex {n : Nat} {body : Nat → Fm} (k : Nat) : k < n → Der (body k) → Der (.ex n body)

inductive Ref : Fm → Prop
  | eq {a b : Tm} : ev a ≠ ev b → Ref (.eq a b)
  | neg {f : Fm} : Der f → Ref (.neg f)
  | andL {f g : Fm} : Ref f → Ref (.and f g)
  | andR {f g : Fm} : Ref g → Ref (.and f g)
  | all {n : Nat} {body : Nat → Fm} (k : Nat) : k < n → Ref (body k) → Ref (.all n body)
  | ex {n : Nat} {body : Nat → Fm} : (∀ k, k < n → Ref (body k)) → Ref (.ex n body)
end

theorem main (f : Fm) : (Der f ↔ Tr f) ∧ (Ref f ↔ ¬ Tr f) := by
  induction f with
  | eq a b =>
    refine ⟨⟨fun h => ?_, fun h => .eq h⟩, ⟨fun h => ?_, fun h => .eq h⟩⟩
    · cases h with | eq h => exact h
    · cases h with | eq h => exact h
  | neg f ih =>
    refine ⟨⟨fun h => ?_, fun h => .neg (ih.2.2 h)⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with | neg r => exact ih.2.1 r
    · cases h with | neg d => exact fun hn => hn (ih.1.1 d)
    · exact .neg (ih.1.2 (Classical.not_not.mp h))
  | and f g ihf ihg =>
    refine ⟨⟨fun h => ?_, fun h => .and (ihf.1.2 h.1) (ihg.1.2 h.2)⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with | and a b => exact ⟨ihf.1.1 a, ihg.1.1 b⟩
    · cases h with
      | andL r => exact fun hh => ihf.2.1 r hh.1
      | andR r => exact fun hh => ihg.2.1 r hh.2
    · by_cases hf : Tr f
      · exact .andR (ihg.2.2 (fun hg => h ⟨hf, hg⟩))
      · exact .andL (ihf.2.2 hf)
  | all n body ih =>
    refine ⟨⟨fun h => ?_, fun h => .all (fun k hk => (ih k).1.2 (h k hk))⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with | all h => exact fun k hk => (ih k).1.1 (h k hk)
    · cases h with | all k hk r => exact fun hall => (ih k).2.1 r (hall k hk)
    · have : ∃ k, k < n ∧ ¬ Tr (body k) := by
        apply Classical.byContradiction
        intro hno
        apply h
        intro k hk
        apply Classical.byContradiction
        intro hk'
        exact hno ⟨k, hk, hk'⟩
      obtain ⟨k, hk, hk'⟩ := this
      exact .all k hk ((ih k).2.2 hk')
  | ex n body ih =>
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with | ex k hk d => exact ⟨k, hk, (ih k).1.1 d⟩
    · obtain ⟨k, hk, t⟩ := h
      exact .ex k hk ((ih k).1.2 t)
    · cases h with
      | ex h =>
        intro hh
        obtain ⟨k, hk, t⟩ := hh
        exact (ih k).2.1 (h k hk) t
    · exact .ex (fun k hk => (ih k).2.2 (fun t => h ⟨k, hk, t⟩))

theorem consistent (f : Fm) : ¬ (Der f ∧ Ref f) :=
  fun ⟨d, r⟩ => (main f).2.1 r ((main f).1.1 d)

theorem sound (f : Fm) : Der f → Tr f := (main f).1.1
theorem complete (f : Fm) : Tr f → Der f := (main f).1.2
theorem refutation_complete (f : Fm) : ¬ Tr f → Ref f := (main f).2.2

def trB : Fm → Bool
  | .eq a b => decide (ev a = ev b)
  | .neg f => !trB f
  | .and f g => trB f && trB g
  | .all n body => (List.range n).all (fun k => trB (body k))
  | .ex n body => (List.range n).any (fun k => trB (body k))

theorem trB_iff (f : Fm) : trB f = true ↔ Tr f := by
  induction f with
  | eq a b => simp [trB, Tr]
  | neg f ih =>
    show (!trB f) = true ↔ ¬ Tr f
    rw [← ih]
    simp
  | and f g ihf ihg => simp [trB, Tr, ihf, ihg]
  | all n body ih => simp [trB, Tr, List.all_eq_true, List.mem_range, ih]
  | ex n body ih => simp [trB, Tr, List.any_eq_true, List.mem_range, ih]

theorem effective (f : Fm) : Der f ↔ trB f = true := by
  rw [trB_iff]; exact main f |>.1

def chainF : Fm :=
  .neg (.eq (.conj (.val .nullifiedZero) (.val (.positive 1))) (.val (.negative 1)))

theorem chain_der : Der chainF := (effective _).2 (by decide)

def boundedF : Fm :=
  .all 8 (fun m => .all 8 (fun n =>
    .neg (.eq (.conj (.val .nullifiedZero) (.val (.positive m))) (.val (.negative n)))))

theorem bounded_der : Der boundedF := (effective _).2 (by decide)

-- Nested terms: (S & T) & Q = X.
def S1 : Tm := .val (.positive 1)
def nested : Tm := .conj (.conj S1 S1) S1

theorem nested_right : Der (.eq nested (.val (.positive 3))) := (effective _).2 (by decide)
theorem nested_wrong_refuted : Ref (.eq nested (.val (.positive 4))) :=
  (main _).2.2 (by simp only [Tr]; decide)
-- The negation of a failed account is itself derivable, so such a "G" is not unprovable.
theorem failed_account_negation_derivable : Der (.neg (.eq nested (.val (.positive 4)))) :=
  .neg nested_wrong_refuted
-- Compound sentences over nested terms are decided and derivable together.
theorem compound_der : Der (.and (.eq nested (.val (.positive 3)))
    (.neg (.eq nested (.val (.positive 4))))) :=
  .and nested_right failed_account_negation_derivable

#print axioms main
#print axioms effective
#print axioms chain_der
