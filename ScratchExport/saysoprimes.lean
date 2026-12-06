def S (n : Nat) : List Nat := (List.range (n / 2 + 1)).map (fun i => n - 2 * i)
def depth (n m : Nat) : Nat := (n - m) / 2
def absdN (a b : Nat) : Nat := if a ≤ b then b - a else a - b
def prodSS (m k : Nat) : List Nat := ((S k).map fun s => m * s).eraseDups

def primes : List Nat := [2, 3, 5, 7]

-- Scope of each neutral prime with the nullified-pair count behind each member.
#eval primes.map fun p => (p, S p, (S p).map (depth p), (S p).contains 0)

-- Every pair of these primes: scope of the pair, outbound member, inverse member, nullified pairs of the inverse.
#eval (primes.flatMap fun p => (primes.filter (p ≤ ·)).map fun q => (p, q, p + q, absdN p q, min p q))

-- Grouped products |p| ^& |q| and |q| ^& |p|.
#eval (primes.flatMap fun p => (primes.filter (p < ·)).map fun q => (p, q, prodSS p q, prodSS q p))

-- Even numbers reached as sums of two of these primes, with each representation and its nullified depth.
#eval ([4, 6, 8, 10, 12, 14].map fun n =>
  (n, (primes.flatMap fun p => (primes.filter (p ≤ ·)).filterMap fun q =>
    if p + q = n then some (p, q) else none)))

-- Members of each prime's scope that are themselves primes among 2, 3, 5, 7.
#eval primes.map fun p => (p, (S p).filter (fun m => primes.contains m))

-- Scope members that are not prime appear too: composites and 1.
#eval primes.map fun p => (p, (S p).filter (fun m => !primes.contains m))
