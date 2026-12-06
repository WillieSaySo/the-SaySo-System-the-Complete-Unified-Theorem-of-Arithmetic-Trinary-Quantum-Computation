inductive Kind where
  | neutral | super

def members : Kind → Nat → List Nat
  | .super, n => [n]
  | .neutral, n => (List.range (n / 2 + 1)).map (fun i => n - 2 * i)

-- Candidate rule: a neutral value self-nullifies when grouped, so each group count y contributes the full scope of y.
def prodM2 (a b : Kind × Nat) : List Nat :=
  match a.1 with
  | .super => ((members b.1 b.2).map (fun y => a.2 * y)).eraseDups
  | .neutral =>
      ((members .neutral a.2).flatMap fun x =>
        (members b.1 b.2).flatMap fun y =>
          (members .neutral y).map fun s => x * s).eraseDups

def sameSet (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

#eval prodM2 (.super, 3) (.neutral, 2)
#eval prodM2 (.neutral, 3) (.super, 2)
#eval prodM2 (.super, 3) (.super, 2)
#eval prodM2 (.neutral, 2) (.neutral, 3)
#eval prodM2 (.neutral, 2) (.super, 3)
#eval prodM2 (.super, 2) (.neutral, 3)

-- Your four stated results.
theorem case1 : sameSet (prodM2 (.super, 3) (.neutral, 2)) [6, 0] = true := by decide
theorem case2 : sameSet (prodM2 (.neutral, 3) (.super, 2)) [6, 2, 0] = true := by decide
theorem case3 : sameSet (prodM2 (.super, 3) (.super, 2)) [6] = true := by decide
theorem case4 : sameSet (prodM2 (.neutral, 2) (.neutral, 3)) [6, 2, 0] = true := by decide

-- Under this rule the order of the operands matters.
theorem order_matters_1 :
    sameSet (prodM2 (.super, 3) (.neutral, 2)) (prodM2 (.neutral, 2) (.super, 3)) = false := by decide
theorem order_matters_2 :
    sameSet (prodM2 (.neutral, 3) (.super, 2)) (prodM2 (.super, 2) (.neutral, 3)) = false := by decide
