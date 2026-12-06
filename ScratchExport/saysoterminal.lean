import IncompletenessReal

-- The definition's own value: negating the unrealizable reverse order is never the terminal point.
theorem strict_negation_never_terminal (x : Nat)
    (d : Decidable ((-(x : Int)) > 0 ∧ 0 > (x : Int))) :
    radialNegation ((-(x : Int)) > 0 ∧ 0 > (x : Int)) d = radialNeutralZero := by
  have hn : ¬ ((-(x : Int)) > 0 ∧ 0 > (x : Int)) := by omega
  cases d with
  | isTrue h => exact absurd h hn
  | isFalse _ => rfl

-- With a non-strict chain read numerically, the claim is realized at x = 0 and negation errs.
theorem ge_negation_errs_at_zero
    (d : Decidable ((-(0 : Int)) ≥ 0 ∧ 0 ≥ (0 : Int))) :
    radialNegation ((-(0 : Int)) ≥ 0 ∧ 0 ≥ (0 : Int)) d = .terminalZero := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact absurd (by omega) h

-- In the project's own radial order, the project's definition already avoids the terminal point.
theorem project_negation_never_terminal (m : Nat) :
    radialNegation (radialDescendingOrder m)
      (isFalse (reverse_radial_order_is_not_realizable m)) ≠ .terminalZero := by
  rw [radial_negation_of_reverse_order_is_neutral]
  intro h
  cases h

-- Compiled values of like-with-like in the project's table.
theorem like_with_like_values :
    resourceConjunction .nullifiedZero .nullifiedZero = .superposed 1 ∧
      resourceConjunction .voidedZero .voidedZero = .superposed 1 ∧
      resourceConjunction .nullifiedZero .voidedZero = .terminalZero ∧
      resourceConjunction .voidedZero .nullifiedZero = .terminalZero := by
  decide

-- Mixed cases are the only ones that reach the terminal point.
theorem terminal_only_from_mixed_or_terminal (a b : OperationalValue)
    (h : resourceConjunction a b = .terminalZero) :
    a = .terminalZero ∨ b = .terminalZero ∨
      (a = .nullifiedZero ∧ b = .voidedZero) ∨ (a = .voidedZero ∧ b = .nullifiedZero) := by
  cases a <;> cases b <;> simp_all [resourceConjunction, inheritedOpposedValue]

#print axioms strict_negation_never_terminal
#print axioms terminal_only_from_mixed_or_terminal
