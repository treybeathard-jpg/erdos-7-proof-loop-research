import Init


namespace FixedX81

def extend (coeffs : List Int) (atom : Int × Int) : List Int :=
  (coeffs ++ [0]).zipWith (fun x y => atom.2 * x + atom.1 * y) (0 :: coeffs)

def signs : List Int := [1, 0, -1, -1, 2, 9, 9, -50, -267, -413]

def numerator (xs : List (Int × Int)) : Int :=
  ((xs.foldl extend [1]).zipWith (· * ·) signs).sum

def subsets : List (Int × Int) → List (List (Int × Int))
  | [] => [[]]
  | x :: xs => let t := subsets xs; t ++ t.map (x :: ·)

def positive (qs : List Int) : Bool :=
  let atoms := ((505 - 164 : Int), (164 : Int)) :: qs.map (fun q => ((1 : Int), q - 2))
  (subsets atoms).all (fun s => decide (0 < numerator s))

def remainingFive : List (List Int) :=
  [[13,17,19,23,29,31,37,41], [13,17,19,23,29,31,37,43],
   [13,17,19,23,29,31,37,47], [13,17,19,23,29,31,37,53],
   [13,17,19,23,29,31,41,43]]

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem fixed_anchor_arithmetic :
    (∀ u h c : Nat, u ≤ 330 → 1970 ≤ h + u → c + u ≤ h + 3740 →
       1640 ≤ h ∧ 164*c ≤ 505*h ∧
       98612590 + 671837*c ≤ 2128896*h ∧
       1706013177310 + 27661290617*c ≤ 86216787069*h) ∧
    remainingFive.all positive = true := by
  constructor
  · intro u h c hu hh hc
    omega
  · decide

end FixedX81


