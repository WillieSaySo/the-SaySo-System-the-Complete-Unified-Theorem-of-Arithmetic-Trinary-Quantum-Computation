-- A: the account holds. E: the stated result equals scope-then-particularization. A and E are equivalent for every real theta,
-- so only the rows (A,E) = (T,T) and (F,F) occur.
def iffB (a b : Bool) : Bool := a == b
def andB (a b : Bool) : Bool := a && b

-- Reading 1: the project's reading, with the inner "=" as iff: A iff (E iff A).
def r1 (a e : Bool) : Bool := iffB a (iffB e a)
-- Reading 2: the dynamic "=" inside, iff outside: A iff (E = A) where = is true only at T,T.
def r2 (a e : Bool) : Bool := iffB a (andB e a)
-- Reading 3: the dynamic "=" both inside and outside.
def r3 (a e : Bool) : Bool := andB a (andB e a)

#eval [r1 true true, r1 false false]
#eval [r2 true true, r2 false false]
#eval [r3 true true, r3 false false]

-- Readings 1 and 3 hold exactly for the canonical result; reading 2 holds for any stated result.
theorem r1_discriminates : r1 true true = true ∧ r1 false false = false := by decide
theorem r3_discriminates : r3 true true = true ∧ r3 false false = false := by decide
theorem r2_does_not_discriminate : r2 true true = true ∧ r2 false false = true := by decide

-- The scope in the formula, |1| ^& [Delta + Mu], is the neutral scope of Delta + Mu.
def S (n : Nat) : List Nat := (List.range (n / 2 + 1)).map (fun i => n - 2 * i)
def prodSS (m k : Nat) : List Nat := ((S k).map fun s => m * s).eraseDups

theorem unit_grouped_is_scope : prodSS 1 8 = S 8 ∧ prodSS 1 7 = S 7 := by decide
#eval (List.range 20).all fun n => prodSS 1 n == S n
