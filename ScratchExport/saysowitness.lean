-- A false universal statement is contradicted by a single ground instance.
theorem false_universal_has_a_witness (P : Nat → Prop) (h : ¬ ∀ n, P n) : ∃ n, ¬ P n :=
  Classical.not_forall.mp h

-- A true existential statement is established by a single ground instance.
theorem true_existential_has_a_witness (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n := h

-- A false existential statement is contradicted only by all instances together, so no finite check of instances refutes it.
theorem finite_checks_do_not_refute_an_existential (N : Nat) :
    ∃ P : Nat → Prop, (∀ n, n < N → ¬ P n) ∧ ∃ n, P n :=
  ⟨fun n => N ≤ n, fun n hn h => by omega, ⟨N, Nat.le_refl N⟩⟩

theorem false_existential_is_all_instances_false (P : Nat → Prop) (h : ¬ ∃ n, P n) : ∀ n, ¬ P n :=
  fun n hn => h ⟨n, hn⟩
