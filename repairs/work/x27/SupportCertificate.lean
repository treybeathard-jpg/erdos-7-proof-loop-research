import Mathlib

namespace SupportCertificate

/-- Coefficients of the numerator of ∏ (den + num * t), in ascending degree. -/
def extend (coeffs : List Int) (atom : Int × Int) : List Int :=
  (coeffs ++ [0]).zipWith (fun x y => atom.2 * x + atom.1 * y) (0 :: coeffs)

/-- Signed counts of set partitions without singleton blocks through degree nine. -/
def signs : List Int := [1, 0, -1, -1, 2, 9, 9, -50, -267, -413]

def numerator (xs : List (Int × Int)) : Int :=
  ((xs.foldl extend [1]).zipWith (· * ·) signs).sum

def atoms (num den : Int) (qs : List Int) : List (Int × Int) :=
  (num - den, den) :: qs.map (fun q => (1, q - 2))

def positive (num den : Int) (qs : List Int) : Bool :=
  (atoms num den qs).sublists.all (fun s => decide (0 < numerator s))

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact positivity for every coordinate subset in the X27 eight-prime test. -/
theorem x27_eight : positive 21751 5967 [17,19,23,29,31,37,41,43] = true := by decide

theorem x49_seven : positive 12347 3745 [13,17,19,23,29,31,37] = true := by decide
theorem x81_seven : positive 5349 1658 [13,17,19,23,29,31,37] = true := by decide
theorem x189_eight : positive 891 287 [13,17,19,23,29,31,37,41] = true := by decide
theorem x297_eight : positive 81 26 [13,17,19,23,29,31,37,41] = true := by decide

#print axioms x27_eight
#print axioms x49_seven
#print axioms x81_seven
#print axioms x189_eight
#print axioms x297_eight
end SupportCertificate
