import IncompletenessReal.Basic

structure AuditPair where
	left : Nat
	right : Nat

def auditPairHasValues (pair : AuditPair) : Prop :=
	pair.left = 1 ∧ pair.right = 2

theorem audit_pair_has_values_iff (pair : AuditPair) :
		auditPairHasValues pair ↔ pair = { left := 1, right := 2 } := by
	cases pair with
	| mk left right =>
		constructor
		· intro account
			rcases account with ⟨leftMatches, rightMatches⟩
			change AuditPair.mk left right = AuditPair.mk 1 2
			cases leftMatches
			cases rightMatches
			rfl
		· intro resultIdentity
			cases resultIdentity
			exact ⟨rfl, rfl⟩

#print axioms audit_pair_has_values_iff
#print axioms radial_equation_has_completed_result_iff
#print axioms radial_equation_has_completed_world_result_iff
#print axioms parenthesis_corrected_equation_account_iff
#print axioms parenthesis_corrected_equation_decision
#print axioms parenthesis_corrected_equation_decides_iff
#print axioms prov_say_so_conjunction_decision_theorem

#print radial_equation_has_completed_result_iff