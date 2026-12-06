def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || n % d != 0)

def S (n : Nat) : List Nat := (List.range (n / 2 + 1)).map (fun i => n - 2 * i)

-- The joint predicate on a scope member m (the gap) of the even number N: both complementary numbers are prime.
def J (N m : Nat) : Bool := isPrime ((N - m) / 2) && isPrime ((N + m) / 2)

-- The gaps available at N, in the order of the scope (largest member first).
def gaps (N : Nat) : List Nat := ((S N).filter (fun m => J N m)).reverse

def evens (lo hi : Nat) : List Nat := (List.range ((hi - lo) / 2 + 1)).map (fun i => lo + 2 * i)

-- N, number of representations, smallest gap.
#eval (evens 4 60).map (fun N => (N, (gaps N).length, (gaps N).head?))

-- Goldbach holds at every even N from 4 to 600 in this form.
#eval (evens 4 600).all (fun N => !(gaps N).isEmpty)

-- Largest smallest-gap seen up to 600, and where.
#eval ((evens 4 600).map (fun N => (N, (gaps N).head?.getD 0))).foldl
  (fun acc x => if x.2 > acc.2 then x else acc) (0, 0)

-- Which gaps occur at all up to 600.
#eval ((evens 4 600).flatMap gaps).eraseDups.length
#eval (((evens 4 600).flatMap gaps).eraseDups.filter (fun m => m < 30)).length

-- Every gap that occurs is even.
#eval ((evens 4 600).flatMap gaps).all (fun m => m % 2 == 0)

-- The fewest representations seen up to 600.
#eval ((evens 6 600).map (fun N => ((gaps N).length, N))).foldl
  (fun acc x => if x.1 < acc.1 then x else acc) (1000, 0)
