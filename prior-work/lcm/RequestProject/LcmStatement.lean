module
public import RequestProject.Statements
@[expose] public section
namespace SchroederCovering

def oddCoverLcmStatement : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → F.DistinctModuli → F.OddModuli → F.Covers →
    168131152814625 ≤ (Finset.univ : Finset (Fin F.size)).lcm F.m

#print axioms oddCoverLcmStatement
end SchroederCovering
