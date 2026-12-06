def S (n : Nat) : List Nat := (List.range (n / 2 + 1)).map (fun i => n - 2 * i)

-- |m| ^& |k|: k copies of |m| conjoined.
def prodSS (m k : Nat) : List Nat := ((S k).map fun s => m * s).eraseDups

def maxOf (l : List Nat) : Nat := l.foldl max 0

-- Division recovers one operand from the result and the other operand.
def divByGrouping (r : List Nat) (k : Nat) : Nat := maxOf r / k
def divByValue (r : List Nat) (m : Nat) : Nat := maxOf r / m

-- What the result set exposes: the outbound member, the nullified member iff the grouping count is even, and the size.
def exposes (m k : Nat) : Bool :=
  maxOf (prodSS m k) == m * k &&
  (prodSS m k).contains 0 == (k % 2 == 0) &&
  (prodSS m k).length == k / 2 + 1

#eval (List.range 12).all fun m => (List.range 12).all fun k => exposes (m + 1) (k + 1)

#eval (List.range 12).all fun m => (List.range 12).all fun k =>
  divByGrouping (prodSS (m + 1) (k + 1)) (k + 1) == m + 1 &&
  divByValue (prodSS (m + 1) (k + 1)) (m + 1) == k + 1

-- The two divisions are the ordinary ones on the outbound member, for all values.
theorem division_by_grouping_for_all (m k : Nat) (hk : 0 < k) : (m * k) / k = m :=
  Nat.mul_div_cancel m hk

theorem division_by_value_for_all (m k : Nat) (hm : 0 < m) : (m * k) / m = k :=
  Nat.mul_div_cancel_left k hm

-- Order shows in the result set: |3| ^& |2| and |2| ^& |3| differ although both have outbound member 6.
#eval prodSS 3 2
#eval prodSS 2 3
theorem same_outbound_different_sets : maxOf (prodSS 3 2) = maxOf (prodSS 2 3) ∧ prodSS 3 2 ≠ prodSS 2 3 := by decide
