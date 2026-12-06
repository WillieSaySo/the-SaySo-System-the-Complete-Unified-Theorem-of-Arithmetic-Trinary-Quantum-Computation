import IncompletenessReal

theorem neg_account (δ μ θ) :
    ¬ ParenthesisCorrectedEquationAccount δ μ θ ↔ θ ≠ completedRadialEquationWorldResult δ μ :=
  not_congr (parenthesis_corrected_equation_account_iff δ μ θ)

theorem forall_account (n μ : Nat) (θ : Nat → CompletedRadialEquationWorldResult) :
    (∀ x, x < n → ParenthesisCorrectedEquationAccount x μ (θ x)) ↔
      ∀ x, x < n → θ x = completedRadialEquationWorldResult x μ :=
  ⟨fun h x hx => (parenthesis_corrected_equation_account_iff x μ (θ x)).1 (h x hx),
   fun h x hx => (parenthesis_corrected_equation_account_iff x μ (θ x)).2 (h x hx)⟩

theorem exists_account (n μ : Nat) (θ : Nat → CompletedRadialEquationWorldResult) :
    (∃ x, x < n ∧ ParenthesisCorrectedEquationAccount x μ (θ x)) ↔
      ∃ x, x < n ∧ θ x = completedRadialEquationWorldResult x μ :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (parenthesis_corrected_equation_account_iff x μ (θ x)).1 h⟩,
   fun ⟨x, hx, h⟩ => ⟨x, hx, (parenthesis_corrected_equation_account_iff x μ (θ x)).2 h⟩⟩

#print axioms forall_account
