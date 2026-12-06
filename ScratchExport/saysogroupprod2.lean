inductive Kind where
  | neutral | super

-- A neutral number expands to its scope of super members; a super number is itself.
def members : Kind → Nat → List Nat
  | .super, n => [n]
  | .neutral, n => (List.range (n / 2 + 1)).map (fun i => n - 2 * i)

def prodSet (a b : Kind × Nat) : List Nat :=
  ((members a.1 a.2).flatMap fun x => (members b.1 b.2).map fun y => x * y).eraseDups

def sameSet (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

#eval prodSet (.super, 3) (.neutral, 2)
#eval prodSet (.neutral, 3) (.super, 2)
#eval prodSet (.super, 3) (.super, 2)
#eval prodSet (.neutral, 2) (.neutral, 3)
#eval prodSet (.neutral, 2) (.super, 3)
#eval prodSet (.super, 2) (.neutral, 3)

theorem case1 : sameSet (prodSet (.super, 3) (.neutral, 2)) [6, 0] = true := by decide
theorem case2_pairwise : sameSet (prodSet (.neutral, 3) (.super, 2)) [6, 2] = true := by decide
theorem case2_stated_differs : sameSet (prodSet (.neutral, 3) (.super, 2)) [6, 2, 0] = false := by decide
theorem case3 : sameSet (prodSet (.super, 3) (.super, 2)) [6] = true := by decide
theorem case4 : sameSet (prodSet (.neutral, 2) (.neutral, 3)) [6, 2, 0] = true := by decide

-- The product set commutes for these swapped operand orders.
theorem swap1 : sameSet (prodSet (.neutral, 2) (.super, 3)) (prodSet (.super, 3) (.neutral, 2)) = true := by decide
theorem swap2 : sameSet (prodSet (.super, 2) (.neutral, 3)) (prodSet (.neutral, 3) (.super, 2)) = true := by decide
