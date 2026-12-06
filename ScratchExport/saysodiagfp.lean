import IncompletenessReal

-- `=` as two-way production: true only when both sides are true.
-- Fixed point: A ↔ (E = A).
theorem fixed_point_form (A E : Prop) : (A ↔ (E ∧ A)) ↔ (A → E) :=
  ⟨fun h a => ((h.1 a).1), fun h => ⟨fun a => ⟨h a, a⟩, fun ea => ea.2⟩⟩

-- The project's account satisfies it for every δ μ θ.
theorem project_fixed_point (δ μ : Nat) (θ : CompletedRadialEquationWorldResult) :
    ParenthesisCorrectedEquationAccount δ μ θ ↔
      ((θ = completedRadialEquationWorldResult δ μ) ∧
        ParenthesisCorrectedEquationAccount δ μ θ) := by
  have h := parenthesis_corrected_equation_account_iff δ μ θ
  exact ⟨fun a => ⟨h.1 a, a⟩, fun ea => ea.2⟩

-- Diagonal (Gödel) polarity on the same operator: G ↔ ¬(E = G).
theorem diagonal_solutions (G E : Prop) : (G ↔ ¬ (E ∧ G)) ↔ (G ∧ ¬ E) := by
  constructor
  · intro h
    by_cases g : G
    · exact ⟨g, fun e => (h.1 g) ⟨e, g⟩⟩
    · exact (g (h.2 (fun eg => g eg.2))).elim
  · rintro ⟨g, ne⟩
    exact ⟨fun _ eg => ne eg.1, fun _ => g⟩

theorem diagonal_unsat_when_E (G E : Prop) (e : E) : ¬ (G ↔ ¬ (E ∧ G)) := by
  intro h
  have := (diagonal_solutions G E).1 h
  exact this.2 e

-- Same with ordinary iff in place of `=`.
theorem diagonal_unsat_iff (G E : Prop) (e : E) : ¬ (G ↔ ¬ (E ↔ G)) := by
  intro h
  by_cases g : G
  · exact (h.1 g) ⟨fun _ => g, fun _ => e⟩
  · exact g (h.2 (fun eg => g (eg.1 e)))

-- At the correct result, no diagonal sentence exists for the project's account.
theorem no_diagonal_at_correct_result (δ μ : Nat) (G : Prop) :
    ¬ (G ↔ ¬ ((completedRadialEquationWorldResult δ μ = completedRadialEquationWorldResult δ μ) ∧ G)) :=
  diagonal_unsat_when_E G _ rfl

-- Every scope is accounted: provability of any scope is true, so ¬Prov(scope) is false.
theorem every_scope_accounted (n : Nat) :
    ∃ acc : RadialComparisonAccounting n n 0, acc.outcome = superposedConjunctionResult n 0 :=
  (completed_unit_iteration_iff_comparison_accounting n n 0
    (by simp [outboundInverseComparisonTotal, same_polarity_conjunction_measures_as_sum])).1 rfl

#print axioms project_fixed_point
#print axioms diagonal_unsat_when_E
#print axioms every_scope_accounted
