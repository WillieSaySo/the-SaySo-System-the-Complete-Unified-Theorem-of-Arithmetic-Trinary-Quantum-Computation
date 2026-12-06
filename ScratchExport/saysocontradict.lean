import IncompletenessReal

-- A stated result that differs from the canonical one contradicts the account.
theorem false_equation_contradicts_account (delta mu : Neutral)
    (theta : CompletedRadialEquationWorldResult)
    (h : theta ≠ completedRadialEquationWorldResult delta mu) :
    ¬ ParenthesisCorrectedEquationAccount delta mu theta :=
  fun account => h ((parenthesis_corrected_equation_account_iff delta mu theta).1 account)

-- Two different stated results cannot both satisfy the account: the account is functional.
theorem account_is_functional (delta mu : Neutral)
    (t1 t2 : CompletedRadialEquationWorldResult)
    (h1 : ParenthesisCorrectedEquationAccount delta mu t1)
    (h2 : ParenthesisCorrectedEquationAccount delta mu t2) : t1 = t2 := by
  rw [(parenthesis_corrected_equation_account_iff delta mu t1).1 h1,
    (parenthesis_corrected_equation_account_iff delta mu t2).1 h2]

-- A false universal statement over decidable instances always has a finite contradicting instance.
theorem false_universal_has_contradicting_instance (psi : Nat → Prop) (h : ¬ ∀ n, psi n) :
    ∃ n, ¬ psi n :=
  Classical.byContradiction fun hn => h fun n => Classical.byContradiction fun hp => hn ⟨n, hp⟩

-- A true universal statement has no such witness: finite instances never certify it.
theorem finite_instances_do_not_certify_universal (N : Nat) :
    ∃ psi : Nat → Prop, (∀ n, n < N → psi n) ∧ ¬ ∀ n, psi n :=
  ⟨fun n => n < N, fun _ h => h, fun h => by have := h N; omega⟩
