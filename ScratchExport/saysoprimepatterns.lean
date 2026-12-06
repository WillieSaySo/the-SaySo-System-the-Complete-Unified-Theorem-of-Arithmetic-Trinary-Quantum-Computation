def S (n : Nat) : List Nat := (List.range (n / 2 + 1)).map (fun i => n - 2 * i)
def depth (n m : Nat) : Nat := (n - m) / 2
def absdN (a b : Nat) : Nat := if a ≤ b then b - a else a - b
def prodSS (m k : Nat) : List Nat := ((S k).map fun s => m * s).eraseDups

def ps : List Nat := [2, 3, 5, 7]

-- Scope members with their nullified-pair counts.
#eval ps.map fun n => (n, (S n).map fun m => (m, depth n m))

-- Pair sums, inverse members and the nullified depth of the inverse member.
#eval (ps.flatMap fun p => ps.filterMap fun q =>
  if p ≤ q then some (p, q, p + q, absdN p q, depth (p + q) (absdN p q)) else none)

-- Even sums reached by two odd primes from the set.
#eval ((ps.flatMap fun p => ps.filterMap fun q =>
  if 3 ≤ p && p ≤ q then some (p + q) else none).eraseDups)

-- Grouped products between primes.
#eval (ps.flatMap fun p => ps.filterMap fun q => if p ≠ q then some (p, q, prodSS p q) else none)

-- Nested scopes of the odd primes.
#eval (S 3, S 5, S 7)
