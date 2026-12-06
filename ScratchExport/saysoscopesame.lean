import IncompletenessReal

def sTrue : UnifiedRadialSyntax := .radialExpression (.neutral 4)
def sFalse : UnifiedRadialSyntax := .negation .truth

theorem same_scope : saySoNeutralNumberScope sTrue = saySoNeutralNumberScope sFalse := by
  decide

theorem same_account : saySoCompletedWorldResult sTrue = saySoCompletedWorldResult sFalse := by
  unfold saySoCompletedWorldResult
  rw [same_scope]

theorem same_decision (t : CompletedRadialEquationWorldResult) :
    SaySoDecides sTrue t = SaySoDecides sFalse t := by
  unfold SaySoDecides
  rw [same_scope]

theorem sTrue_true (e : Nat → Neutral) : saySoInterprets e sTrue :=
  .radialExpression e _ rfl

theorem sFalse_refuted (e : Nat → Neutral) : saySoRefutes e sFalse :=
  .negation e _ (.truth e)

theorem sFalse_not_true (e : Nat → Neutral) : ¬ saySoInterprets e sFalse := by
  intro h
  cases h with
  | negation _ _ r => nomatch r

#print axioms same_decision
#print axioms sFalse_not_true
