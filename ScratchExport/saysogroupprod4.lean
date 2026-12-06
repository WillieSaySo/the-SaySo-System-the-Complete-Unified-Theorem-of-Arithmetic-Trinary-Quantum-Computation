inductive Kind where
  | neutral | super

def S (n : Nat) : List Nat := (List.range (n / 2 + 1)).map (fun i => n - 2 * i)

def members : Kind → Nat → List Nat
  | .super, n => [n]
  | .neutral, n => S n

-- |m| ^& |k| is k copies of |m| conjoined: every remaining count of copies, each worth m.
def prodM3 (a b : Kind × Nat) : List Nat :=
  ((members a.1 a.2).flatMap fun m =>
    (members b.1 b.2).flatMap fun k => (S k).map fun s => m * s).eraseDups

def sameSet (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

#eval prodM3 (.super, 3) (.neutral, 2)
#eval prodM3 (.neutral, 3) (.super, 2)
#eval prodM3 (.super, 3) (.super, 2)
#eval prodM3 (.neutral, 2) (.neutral, 3)
#eval prodM3 (.super, 2) (.super, 3)

-- The four stated results, with |3| ^& |2| = |6| | 0.
theorem case1 : sameSet (prodM3 (.super, 3) (.neutral, 2)) [6, 0] = true := by decide
theorem case2 : sameSet (prodM3 (.neutral, 3) (.super, 2)) [6, 2, 0] = true := by decide
theorem case3 : sameSet (prodM3 (.super, 3) (.super, 2)) [6, 0] = true := by decide
theorem case4 : sameSet (prodM3 (.neutral, 2) (.neutral, 3)) [6, 2, 0] = true := by decide

-- Order matters even between two super numbers.
theorem order_matters_super : sameSet (prodM3 (.super, 3) (.super, 2)) (prodM3 (.super, 2) (.super, 3)) = false := by decide

-- An even number of groups gives a nullified member; an odd number does not.
theorem even_groups_nullify : (prodM3 (.super, 5) (.super, 4)).contains 0 = true := by decide
theorem odd_groups_do_not : (prodM3 (.super, 5) (.super, 3)).contains 0 = false := by decide

-- The ordinary product is always the outbound member.
theorem ordinary_product_present : (prodM3 (.super, 7) (.super, 4)).contains 28 = true := by decide

-- Finite check: value and grouping can be recovered from the result for sizes 1 to 10.
#eval (List.range 10).all fun m => (List.range 10).all fun k =>
  (List.range 10).all fun m' => (List.range 10).all fun k' =>
    !(sameSet (prodM3 (.super, m + 1) (.super, k + 1)) (prodM3 (.super, m' + 1) (.super, k' + 1))) ||
      (m == m' && k == k')
