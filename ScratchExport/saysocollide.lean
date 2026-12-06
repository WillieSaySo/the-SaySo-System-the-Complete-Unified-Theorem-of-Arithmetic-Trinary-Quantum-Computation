import IncompletenessReal

-- Three different sentences with the same code under the project's enumeration.
theorem negation_falsity_code : codeUnifiedRadialSyntax (.negation .falsity) = 7 := by decide
theorem neutral_five_code : codeUnifiedRadialSyntax (.radialExpression (.neutral 5)) = 7 := by decide
theorem derivable_atom_code :
    codeUnifiedRadialSyntax (.radialDerivable (.numeral 0) (.numeral 0) (.variable 0)) = 7 := by decide

theorem enumeration_not_injective :
    ¬ ∀ a b : UnifiedRadialSyntax, codeUnifiedRadialSyntax a = codeUnifiedRadialSyntax b → a = b := by
  intro h
  have e := h (.negation .falsity) (.radialExpression (.neutral 5)) (by decide)
  cases e
