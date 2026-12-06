import Init

namespace GlobalNine

/-- Coefficients of the numerator of ∏ (den + num * t), in ascending degree. -/
def extend (coeffs : List Int) (atom : Int × Int) : List Int :=
  (coeffs ++ [0]).zipWith (fun x y => atom.2 * x + atom.1 * y) (0 :: coeffs)

/-- Signed counts of set partitions without singleton blocks through degree ten. -/
def signs : List Int := [1, 0, -1, -1, 2, 9, 9, -50, -267, -413, 2180]

def numerator (xs : List (Int × Int)) : Int :=
  ((xs.foldl extend [1]).zipWith (· * ·) signs).sum

def atoms (num den : Int) (qs : List Int) : List (Int × Int) :=
  (num - den, den) :: qs.map (fun q => (1, q - 2))

def subsets : List (Int × Int) → List (List (Int × Int))
  | [] => [[]]
  | x :: xs => let t := subsets xs; t ++ t.map (x :: ·)

def positive (num den : Int) (qs : List Int) : Bool :=
  (subsets (atoms num den qs)).all (fun s => decide (0 < numerator s))

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem x81_x49_nine :
    positive 16105 5439 [13,17,19,23,29,31,37,41,43] = true ∧
    positive 2133 742 [13,17,19,23,29,31,37,41,43] = true ∧
    positive 9444 3203 [13,17,19,23,29,31,37,41,43] = true := by
  decide
end GlobalNine
