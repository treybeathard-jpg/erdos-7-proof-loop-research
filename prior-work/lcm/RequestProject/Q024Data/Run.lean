module
public import RequestProject.Q024Data.C049
public import RequestProject.CappedM5Close
@[expose] public section
namespace SchroederCovering.Capped.Q024Data
open M5 M5C
def blocks : List Blk := b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ (b8 ++ (b9 ++ (b10 ++ (b11 ++ (b12 ++ (b13 ++ (b14 ++ (b15 ++ (b16 ++ (b17 ++ (b18 ++ (b19 ++ (b20 ++ (b21 ++ (b22 ++ (b23 ++ (b24 ++ (b25 ++ (b26 ++ (b27 ++ (b28 ++ (b29 ++ (b30 ++ (b31 ++ (b32 ++ (b33 ++ (b34 ++ (b35 ++ (b36 ++ (b37 ++ (b38 ++ (b39 ++ (b40 ++ (b41 ++ (b42 ++ (b43 ++ (b44 ++ (b45 ++ (b46 ++ (b47 ++ (b48 ++ (b49)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev stF : St := s49
theorem run : runBlocksC F1010 blocks 5 seedQ024 = some (600001, stF) := by
  unfold blocks
  rw [
    runBlocksC_append _ _ _ _ _ _ c0,
    runBlocksC_append _ _ _ _ _ _ c1,
    runBlocksC_append _ _ _ _ _ _ c2,
    runBlocksC_append _ _ _ _ _ _ c3,
    runBlocksC_append _ _ _ _ _ _ c4,
    runBlocksC_append _ _ _ _ _ _ c5,
    runBlocksC_append _ _ _ _ _ _ c6,
    runBlocksC_append _ _ _ _ _ _ c7,
    runBlocksC_append _ _ _ _ _ _ c8,
    runBlocksC_append _ _ _ _ _ _ c9,
    runBlocksC_append _ _ _ _ _ _ c10,
    runBlocksC_append _ _ _ _ _ _ c11,
    runBlocksC_append _ _ _ _ _ _ c12,
    runBlocksC_append _ _ _ _ _ _ c13,
    runBlocksC_append _ _ _ _ _ _ c14,
    runBlocksC_append _ _ _ _ _ _ c15,
    runBlocksC_append _ _ _ _ _ _ c16,
    runBlocksC_append _ _ _ _ _ _ c17,
    runBlocksC_append _ _ _ _ _ _ c18,
    runBlocksC_append _ _ _ _ _ _ c19,
    runBlocksC_append _ _ _ _ _ _ c20,
    runBlocksC_append _ _ _ _ _ _ c21,
    runBlocksC_append _ _ _ _ _ _ c22,
    runBlocksC_append _ _ _ _ _ _ c23,
    runBlocksC_append _ _ _ _ _ _ c24,
    runBlocksC_append _ _ _ _ _ _ c25,
    runBlocksC_append _ _ _ _ _ _ c26,
    runBlocksC_append _ _ _ _ _ _ c27,
    runBlocksC_append _ _ _ _ _ _ c28,
    runBlocksC_append _ _ _ _ _ _ c29,
    runBlocksC_append _ _ _ _ _ _ c30,
    runBlocksC_append _ _ _ _ _ _ c31,
    runBlocksC_append _ _ _ _ _ _ c32,
    runBlocksC_append _ _ _ _ _ _ c33,
    runBlocksC_append _ _ _ _ _ _ c34,
    runBlocksC_append _ _ _ _ _ _ c35,
    runBlocksC_append _ _ _ _ _ _ c36,
    runBlocksC_append _ _ _ _ _ _ c37,
    runBlocksC_append _ _ _ _ _ _ c38,
    runBlocksC_append _ _ _ _ _ _ c39,
    runBlocksC_append _ _ _ _ _ _ c40,
    runBlocksC_append _ _ _ _ _ _ c41,
    runBlocksC_append _ _ _ _ _ _ c42,
    runBlocksC_append _ _ _ _ _ _ c43,
    runBlocksC_append _ _ _ _ _ _ c44,
    runBlocksC_append _ _ _ _ _ _ c45,
    runBlocksC_append _ _ _ _ _ _ c46,
    runBlocksC_append _ _ _ _ _ _ c47,
    runBlocksC_append _ _ _ _ _ _ c48]
  exact c49
#print axioms run
end SchroederCovering.Capped.Q024Data
