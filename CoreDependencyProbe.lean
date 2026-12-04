import IncompletenessReal.Basic

structure CorePair where
  first : Nat
  second : Nat

def corePairAccount (pair : CorePair) : Prop :=
  pair.first = 1 ∧ pair.second = 2

theorem core_pair_account_iff (pair : CorePair) :
    corePairAccount pair ↔ pair = { first := 1, second := 2 } := by
  cases pair with
  | mk first second =>
      constructor
      · intro account
        rcases account with ⟨firstMatches, secondMatches⟩
        cases firstMatches
        cases secondMatches
        rfl
      · intro resultIdentity
        cases resultIdentity
        exact ⟨rfl, rfl⟩

theorem core_completed_result_iff
    (left right : Neutral) (result : CompletedRadialEquationResult) :
    radialEquationHasCompletedResult left right result ↔
      result = completedRadialEquationResult left right := by
  cases result with
  | mk scope outcomes =>
      constructor
      · intro account
        rcases account with ⟨scopeMatches, outcomesMatch⟩
        cases scopeMatches
        cases outcomesMatch
        rfl
      · intro resultIdentity
        cases resultIdentity
        exact ⟨rfl, rfl⟩

theorem core_superposed_result_iff
    (result : SuperposedConjunctionResult)
    (outbound inverse : OperationalValue) :
    (result.outbound = outbound ∧ result.inverseRemainder = inverse) ↔
      result = { outbound := outbound, inverseRemainder := inverse } := by
  cases result with
  | mk actualOutbound actualInverse =>
      constructor
      · intro account
        rcases account with ⟨outboundMatches, inverseMatches⟩
        cases outboundMatches
        cases inverseMatches
        rfl
      · intro resultIdentity
        cases resultIdentity
        exact ⟨rfl, rfl⟩

theorem core_completed_with_superposed_iff
    (scope : Neutral) (outcomes : SuperposedConjunctionResult)
    (expectedScope : Neutral) (expectedOutcomes : SuperposedConjunctionResult) :
    (scope = expectedScope ∧ outcomes = expectedOutcomes) ↔
      CompletedRadialEquationResult.mk scope outcomes =
        CompletedRadialEquationResult.mk expectedScope expectedOutcomes := by
  constructor
  · intro account
    rcases account with ⟨scopeMatches, outcomesMatch⟩
    cases scopeMatches
    cases outcomesMatch
    rfl
  · intro resultIdentity
    cases resultIdentity
    exact ⟨rfl, rfl⟩

#print axioms core_pair_account_iff
#print axioms core_completed_result_iff
#print axioms core_superposed_result_iff
#print axioms core_completed_with_superposed_iff
#print axioms neutralUnits
#print axioms conjoinRadialUnits
#print axioms composedUnitCount
#print axioms inverseResidualMagnitude
#print axioms inverseRemainderBranch
#print axioms inverseOfSuperposedConjunction
#print axioms inheritedOpposedValue
#print axioms resourceConjunction
#print axioms outboundRadialConjunction
#print axioms superposedConjunctionResult
#print axioms completedRadialEquationResult
#print axioms radialEquationHasCompletedResult
#print axioms radial_equation_has_completed_result_iff