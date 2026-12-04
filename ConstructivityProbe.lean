import IncompletenessReal.Basic

theorem probe_list_member (value : OperationalValue) : value ∈ [value] := by
  simp

theorem probe_nat_trichotomy (left right : Nat) : left = right ∨ left ≠ right := by
  exact Decidable.em (left = right)

theorem probe_list_length_append (left right : List Nat) :
    (left ++ right).length = left.length + right.length := by
  exact List.length_append left right

theorem probe_no_negated_derivation (formula : UnifiedRadialSyntax) :
    ¬ SaySoDerivation (.negation formula) := by
  intro derivation
  cases derivation

#print axioms probe_list_member
#print axioms probe_nat_trichotomy
#print axioms probe_list_length_append
#print axioms probe_no_negated_derivation
