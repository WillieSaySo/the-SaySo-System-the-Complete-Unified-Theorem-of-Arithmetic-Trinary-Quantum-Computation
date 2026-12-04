import IncompletenessReal.Basic

example : SaySoRepresentedDomainCompleteness :=
  say_so_final_theorem.represented_domain_completeness

example : SaySoGlobalSyntacticConsistency :=
  say_so_final_theorem.global_syntactic_consistency

example (environment : Nat → Neutral) {formula : UnifiedRadialSyntax}
    (derivation : PROVSaySo formula) : saySoInterprets environment formula :=
  say_so_final_theorem.internal_derivation_sound environment derivation

example : PROVSaySoConjunctionDecisionTheorem :=
  say_so_final_theorem.conjunction_decision_theorem

#eval parenthesisCorrectedEquationDecides 0
  (codeFormula selfSubstitutedSentence)
  selfSubstitutedSentenceCompletedWorldResult

#eval parenthesisCorrectedEquationDecides 0
  (codeFormula selfSubstitutedSentence)
  (completedRadialEquationWorldResult 1 1)