import IncompletenessReal.Basic

#print axioms selfSubstitutedSentence_is_substitution
#print axioms self_substituted_sentence_has_completed_say_so_account
#print axioms diagonalized_parenthesis_corrected_equation_biconditional
#print axioms church_diagonalization_of_self_substituted_sentence
#print axioms say_so_decidability_theorem
#print axioms diagonalized_parenthesis_corrected_biconditional_iff_original_fixed_point
#print axioms fixedPointSaySoAccount
#print axioms say_so_fixed_point_refutation
#print axioms say_so_final_theorem_closed

def canonicalDiagonalSentenceDecisionWitness : Bool :=
  SaySoDecides (unifyGodelFormula selfSubstitutedSentence)
    (saySoCompletedWorldResult (unifyGodelFormula selfSubstitutedSentence))

def alteredDiagonalSentenceDecisionWitness : Bool :=
  SaySoDecides (unifyGodelFormula selfSubstitutedSentence)
    (completedRadialEquationWorldResult 0
      (saySoNeutralNumberScope (unifyGodelFormula selfSubstitutedSentence) + 1))

example : canonicalDiagonalSentenceDecisionWitness = true := by
  exact say_so_decides_canonical (unifyGodelFormula selfSubstitutedSentence)

example : alteredDiagonalSentenceDecisionWitness = false := by
  decide

#eval codeFormula diagonalTemplate
#eval selfSubstitutedSentenceCode
#eval parenthesisCorrectedEquationDecides 0
  (codeFormula selfSubstitutedSentence)
  selfSubstitutedSentenceCompletedWorldResult
#eval canonicalDiagonalSentenceDecisionWitness
#eval alteredDiagonalSentenceDecisionWitness
