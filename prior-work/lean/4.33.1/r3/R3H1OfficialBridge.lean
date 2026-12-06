import OMAReductions.R_Erdos7_erdos_7_R3
import R3H1PrimeBridge

/-- The merged H1 reduces to the squarefree doubled-3 case. -/
theorem R3H1Bridge.official_h1_iff_double_three :
    OMA.R_Erdos7_erdos_7_R3.H1 ↔ ∃ G, R3H1Bridge.DoubleCover 3 G := by
  change (∃ p F, R3H1Bridge.DoubleCover p F) ↔ _
  constructor
  · rintro ⟨p, F, hF⟩
    exact R3H1Bridge.double_three_of_double_prime hF
  · rintro ⟨G, hG⟩
    exact ⟨3, G, hG⟩

#print axioms R3H1Bridge.official_h1_iff_double_three
