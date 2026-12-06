import OMAReductions.R_Erdos7_erdos_7_R3
import R3H1TauBackend

/-- The exact squarefree witness in merged reduction R3.H1 is impossible. -/
theorem R3H1Bridge.r3h1_false : ¬ OMA.R_Erdos7_erdos_7_R3.H1 := by
  exact R3H1Bridge.no_double_prime

#check R3H1Bridge.r3h1_false
#print axioms R3H1Bridge.r3h1_false
