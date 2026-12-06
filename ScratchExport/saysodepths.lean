def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || n % d != 0)

-- Nullified depths d (the smaller prime) for each even N: all d with d and N - d prime.
def depths (N : Nat) : List Nat :=
  (List.range (N / 2 + 1)).filter fun d => isPrime d && isPrime (N - d)

def evens (lo hi : Nat) : List Nat := (List.range (hi - lo + 1)).map (· + lo) |>.filter (· % 2 == 0)

-- Least depth for each even N up to 60.
#eval (evens 4 60).map fun N => (N, (depths N).headD 0, (depths N).length)

-- Records: the even N where the least depth reaches a new maximum, up to 2000.
def records (hi : Nat) : List (Nat × Nat) :=
  (evens 4 hi).foldl (fun (acc : List (Nat × Nat) × Nat) N =>
    let d := (depths N).headD 0
    if d > acc.2 then (acc.1 ++ [(N, d)], d) else acc) ([], 0) |>.1

#eval records 2000

-- Fewest representations seen at each decade up to 400.
#eval (List.range 40).map fun i =>
  let lo := 4 + 10 * i
  ((evens lo (lo + 9)).map (fun N => (depths N).length)).foldl min 1000
