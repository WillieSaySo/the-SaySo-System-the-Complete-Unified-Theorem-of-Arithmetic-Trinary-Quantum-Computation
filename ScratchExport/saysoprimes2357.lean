def S (n : Nat) : List Nat := (List.range (n / 2 + 1)).map (fun i => n - 2 * i)

-- Nullified unit pairs behind each member m of the scope of n.
def pairsOf (n : Nat) : List (Nat × Nat) := (S n).map (fun m => (m, (n - m) / 2))

-- |m| ^& |k|: k copies of |m| conjoined.
def grp (m k : Nat) : List Nat := ((S k).map fun s => m * s).eraseDups

def primes : List Nat := [2, 3, 5, 7]

#eval primes.map (fun p => (p, S p))
#eval primes.map (fun p => (p, pairsOf p))

-- Every pair of these primes: the sum, the scope of the sum, the inverse member and the nullified depth.
def absd (a b : Nat) : Nat := if a ≤ b then b - a else a - b
#eval (primes.flatMap fun p => primes.filterMap fun q =>
  if p ≤ q then some (p + q, p, q, absd p q, min p q) else none)

-- Even sums only, grouped by sum.
#eval ((primes.flatMap fun p => primes.filterMap fun q =>
  if p ≤ q && (p + q) % 2 == 0 then some (p + q, p, q) else none))

-- Grouped products |p| ^& |q|.
#eval primes.map (fun p => primes.map (fun q => (p, q, grp p q)))

-- Which grouping primes give a nullified member.
#eval primes.map (fun q => (q, (grp 3 q).contains 0, (grp 5 q).contains 0))

-- Sizes of the scopes.
#eval primes.map (fun p => (p, (S p).length))

-- Scope members that are themselves prime, and those that are not (scope of 9 as a composite comparison).
def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || n % d != 0)
#eval [2, 3, 5, 7, 9].map (fun n => (n, (S n).filter isPrime, (S n).filter (fun m => !isPrime m)))
