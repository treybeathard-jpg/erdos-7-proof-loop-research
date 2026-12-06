import Mathlib.Tactic

namespace Zero7KSpine

def posPart (x : ℚ) : ℚ := max x 0

def f11 (n : ℕ) : ℚ :=
  if n = 1 then ((4755591751066709375236993581022453922857 : ℚ) / 1405030724697600000000000000000000000000000) else
  if n = 2 then ((7336971869200209960452468646473418437 : ℚ) / 123489028537875000000000000000000000000) else
  if n = 3 then ((382725335941180593113955020641049080069 : ℚ) / 1363468474368000000000000000000000000000) else
  if n = 4 then ((89220721713014804057667633613399969 : ℚ) / 105141786750000000000000000000000000) else
  if n = 5 then ((8421771690967033704239437216557751 : ℚ) / 4903778880000000000000000000000000) else
  if n = 6 then ((36113041196783762840246371248312973 : ℚ) / 13315121820000000000000000000000000) else
  if n = 7 then ((12149444908622744355844769451879553 : ℚ) / 2996753760000000000000000000000000) else
  if n = 8 then ((2104420290524102118287593022221 : ℚ) / 386977500000000000000000000000) else
  if n = 9 then ((2651126839863232497667655172325997 : ℚ) / 374594220000000000000000000000000) else
  if n = 10 then ((911751849892909845442644643103 : ℚ) / 103194000000000000000000000000) else
  if n = 11 then ((10096283308242995448588665710201 : ℚ) / 945945000000000000000000000000) else
  if n = 12 then ((854485335225667581583853200150387 : ℚ) / 68108040000000000000000000000000) else
  if n = 13 then ((83764464794063079548495581607533 : ℚ) / 5675670000000000000000000000000) else
  if n = 14 then ((1155084279250129720903895019335251 : ℚ) / 68108040000000000000000000000000) else
  if n = 15 then ((1306916242113663200216073389634337 : ℚ) / 68108040000000000000000000000000) else
  if n = 16 then ((730759531765278429311868559597271 : ℚ) / 34054020000000000000000000000000) else
  if n = 17 then ((11420299885298924015151857280239 : ℚ) / 476280000000000000000000000000) else
  if n = 18 then ((69436774727310016314461879254601 : ℚ) / 2619540000000000000000000000000) else
  if n = 20 then ((20865274366655972404234958543131 : ℚ) / 654885000000000000000000000000) else
  if n = 21 then ((168388722356662485020859044227163 : ℚ) / 4864860000000000000000000000000) else
  if n = 22 then ((4724810010284612671425078090949 : ℚ) / 126360000000000000000000000000) else
  if n = 24 then ((976622799202490203795509633604783 : ℚ) / 22702680000000000000000000000000) else
  if n = 25 then ((394720926540379953562966248597859 : ℚ) / 8513505000000000000000000000000) else
  if n = 26 then ((51094009669876480714844164052753 : ℚ) / 1031940000000000000000000000000) else
  if n = 27 then ((461401944267646194819721263827 : ℚ) / 8758750000000000000000000000) else
  if n = 28 then ((543702285744398890576722756140977 : ℚ) / 9729720000000000000000000000000) else
  if n = 30 then ((15726617262286495145407888463593 : ℚ) / 252252000000000000000000000000) else
  if n = 32 then ((4695688433280495841775918668335017 : ℚ) / 68108040000000000000000000000000) else
  if n = 33 then ((494128921389058831212005059884497 : ℚ) / 6810804000000000000000000000000) else
  if n = 34 then ((5185257562015281749924020472888011 : ℚ) / 68108040000000000000000000000000) else
  if n = 35 then ((98736188019529425370881940980827 : ℚ) / 1238328000000000000000000000000) else
  if n = 36 then ((567702678772493246693429459218493 : ℚ) / 6810804000000000000000000000000) else
  if n = 39 then ((645081796864004974709951915846369 : ℚ) / 6810804000000000000000000000000) else
  if n = 40 then ((28681203710820002868173600079217 : ℚ) / 291060000000000000000000000000) else
  if n = 42 then ((3622788587686127838657596374377317 : ℚ) / 34054020000000000000000000000000) else
  if n = 44 then ((1297766407215742974999414264004009 : ℚ) / 11351340000000000000000000000000) else
  if n = 45 then ((29521513433565272667688618223959 : ℚ) / 249480000000000000000000000000) else
  if n = 48 then ((2221989073326983024325645657228929 : ℚ) / 17027010000000000000000000000000) else
  if n = 50 then ((455416587614132588447345001132173 : ℚ) / 3243240000000000000000000000000) else
  if n = 51 then ((9866687562143547509323829719865209 : ℚ) / 68108040000000000000000000000000) else
  if n = 52 then ((308216154689899505890833924316039 : ℚ) / 2063880000000000000000000000000) else
  if n = 54 then ((1540679317334324922804845140368703 : ℚ) / 9729720000000000000000000000000) else
  if n = 55 then ((3698536748455521589948499303422109 : ℚ) / 22702680000000000000000000000000) else
  if n = 56 then ((3802696452943173317889229142961233 : ℚ) / 22702680000000000000000000000000) else
  if n = 60 then ((105631723606231655315303733997093 : ℚ) / 567567000000000000000000000000) else
  if n = 64 then ((2330293358670816087198446923483283 : ℚ) / 11351340000000000000000000000000) else
  if n = 65 then ((7170076619134683774814882002691363 : ℚ) / 34054020000000000000000000000000) else
  if n = 66 then ((3672247142507452776815304034570571 : ℚ) / 17027010000000000000000000000000) else
  if n = 68 then ((855118471617091312714675535509193 : ℚ) / 3783780000000000000000000000000) else
  if n = 70 then ((8051391869251618978465572782115023 : ℚ) / 34054020000000000000000000000000) else
  if n = 72 then ((16821153783462634582725102089917037 : ℚ) / 68108040000000000000000000000000) else
  if n = 75 then ((5981281158734255182680226948248281 : ℚ) / 22702680000000000000000000000000) else
  if n = 78 then ((19084692885034945982719171578785477 : ℚ) / 68108040000000000000000000000000) else
  if n = 80 then ((1418262930891332792244784270091383 : ℚ) / 4864860000000000000000000000000) else
  if n = 84 then ((1378807573236697044116532237497 : ℚ) / 4379375000000000000000000000) else
  if n = 85 then ((809109764892938978321026205104793 : ℚ) / 2522520000000000000000000000000) else
  if n = 90 then ((1086199732347579715762669202978791 : ℚ) / 3095820000000000000000000000000) else
  if n = 96 then ((3304833983784266944135012916558669 : ℚ) / 8513505000000000000000000000000) else
  if n = 102 then ((29536335520658113943953405206502133 : ℚ) / 68108040000000000000000000000000) else
  0

def A11 : ℚ := ((75398546046687658663691 : ℚ) / 8331298828125000000000)
def K11 : ℚ := ((2735943982398370591 : ℚ) / 45703125000000000000000)

def scalarS (a delta : ℚ) (V : ℚ → ℚ) : ℚ :=
  let c : ℚ := 1 / (1 - delta)
  let g : ℚ := c * posPart (a - delta)
  let kap : ℚ := 1 / (1 - min a delta)
  let vc : ℚ := V c
  if kap = c then g + vc else g + max (V kap) (vc - (c - kap) / c)

def stage7_eval (k : ℕ) : ℚ :=
  let delta7 : ℚ := 1 / 3
  let c7 : ℚ := 3 / 2
  let s : ℚ := 1 / 6
  let b : ℚ := 18
  let E1 : ℚ := s
  let E2 : ℚ := 2 * s * s + s
  let E3 : ℚ := 6 * s ^ 3 + 6 * s * s + s
  let kq : ℚ := (k : ℚ)
  let tail7 : ℚ := (1 / (7 ^ 17 : ℚ)) * (A11 * kq * (b + E1) + K11 * (kq ^ 3) * (b ^ 3 + 3 * b ^ 2 * E1 + 3 * b * E2 + E3))
  let V7 : ℚ → ℚ := fun rho =>
    (1 - rho / 7) * f11 k +
    rho * (∑ t ∈ Finset.Icc 1 16, ((6 : ℚ) / (7 ^ (t + 1) : ℚ)) * f11 (k * (1 + t))) +
    rho * tail7
  let A7 : ℚ := c7 / 6 + A11 * (1 + c7 / 6)
  let K7 : ℚ := K11 * (1 + c7 * ((7 * 7 ^ 2 - 2 * 7 + 1 : ℚ) / (6 ^ 3 : ℚ)))
  min (scalarS (kq / 6) delta7 V7) (A7 * kq + K7 * kq ^ 3)

def f7_val (k : ℕ) : ℚ :=
  if k = 1 then ((73512720087724343247348495135717027089213547293668879079539 : ℚ) / 3514487093832007264993707093408000000000000000000000000000000) else
  if k = 2 then ((26958578561817046102111494052199744397435980049266872231 : ℚ) / 89859045012750185752680010911000000000000000000000000000) else
  if k = 3 then ((8472749987233144511545358522133121191919329968402313949 : ℚ) / 6978056183946777885107023872000000000000000000000000000) else
  if k = 4 then ((127006650340252757761455969862212496972730316255509 : ℚ) / 48918375786371621244214500000000000000000000000000) else
  if k = 5 then ((30718501249805029425055291408673460760068599849 : ℚ) / 7020114469747755549465600000000000000000000000) else
  if k = 6 then ((39234954937640972946708984793716350733094130576687 : ℚ) / 6195007265577750253113480000000000000000000000000) else
  0

def beta_val (t : ℕ) : ℚ :=
  if t = 1 then ((1261115024710011591245301350021836683442077578814131301942307 : ℚ) / 4518626263498295054991909120096000000000000000000000000000000) else
  if t = 2 then ((321413772877654116262453270622715745372524247242462239796425491 : ℚ) / 506086141511809046159093821450752000000000000000000000000000000) else
  if t = 3 then ((947208367376233673021411504419180734293124169248402904138657 : ℚ) / 2024344566047236184636375285803008000000000000000000000000000) else
  if t = 4 then ((6164368915157149226889841744830032440755418524097584866323 : ℚ) / 15512218896913687238592914067456000000000000000000000000000) else
  if t = 5 then ((490400257513102689991366929607715304406953693958125811 : ℚ) / 2754300230275867762534253208000000000000000000000000000) else
  0

theorem prop_C1_step_monotone
    (p : ℚ) (hp : 7 ≤ p) (δ ρ F0 F1 u0 u1 : ℚ)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hρ0 : 1 ≤ ρ) (hρ1 : ρ ≤ (1 - δ)⁻¹)
    (h0 : F0 ≤ u0) (h1 : F1 ≤ u1) :
    (1 - ρ / p) * F0 + (ρ / p) * F1 ≤ (1 - ρ / p) * u0 + (ρ / p) * u1 := by
  have hinv : (1 - δ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hρ2 : ρ ≤ 2 := le_trans hρ1 hinv
  have hwp : 0 ≤ ρ / p := div_nonneg (by linarith) (by linarith)
  have hwm : 0 ≤ 1 - ρ / p := by
    have : ρ / p ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left h0 hwm) (mul_le_mul_of_nonneg_left h1 hwp)

theorem prop_C2_p7_weights_pos_and_moments (ρ : ℚ) (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 3 / 2) :
    (0 < 1 - ρ / 7) ∧ (0 < ρ / 7) ∧
    ((1 / 6 : ℚ) = 1 / 6) ∧
    ((2 * (1 / 6 : ℚ) ^ 2 + 1 / 6 : ℚ) = 2 / 9) ∧
    ((6 * (1 / 6 : ℚ) ^ 3 + 6 * (1 / 6 : ℚ) ^ 2 + 1 / 6 : ℚ) = 13 / 36) ∧
    (((7 * 7 ^ 2 - 2 * 7 + 1 : ℚ) / (6 ^ 3 : ℚ)) = 55 / 36) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem prop_B2_far_tail_constants :
    (2 ^ 23 < (10 ^ 7 : ℕ)) ∧
    ((14 : ℚ) + 24 / (10 ^ 7 : ℚ) + 12 / (10 ^ 14 : ℚ) < 115 / 8) ∧
    ((115 / 8 : ℚ) * (2 / 23 : ℚ) = 5 / 4) ∧
    ((∑ k ∈ Finset.range 6, (5 / 4 : ℚ) ^ k / (Nat.factorial k : ℚ)) + ((5 / 4 : ℚ) ^ 6 / 720) / (1 - 5 / 28 : ℚ) < 7 / 2) ∧
    ((32 / 27 : ℚ) * (2 / 23 : ℚ) * (7 / 2 : ℚ) / (1 - 7 / 8 : ℚ) = 1792 / 621) ∧
    ((621 : ℤ) * 28856682770 = 1792 * (10 ^ 10 : ℤ) + 170) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [Finset.sum_range_succ, Nat.factorial], by norm_num, by norm_num⟩

theorem f7_eq_stage7_1 : stage7_eval 1 = f7_val 1 := by
  norm_num [stage7_eval, scalarS, f11, A11, K11, f7_val, posPart, min_def, max_def, Finset.sum_Icc_succ_top]

theorem f7_eq_stage7_2 : stage7_eval 2 = f7_val 2 := by
  norm_num [stage7_eval, scalarS, f11, A11, K11, f7_val, posPart, min_def, max_def, Finset.sum_Icc_succ_top]

theorem f7_eq_stage7_3 : stage7_eval 3 = f7_val 3 := by
  norm_num [stage7_eval, scalarS, f11, A11, K11, f7_val, posPart, min_def, max_def, Finset.sum_Icc_succ_top]

theorem f7_eq_stage7_4 : stage7_eval 4 = f7_val 4 := by
  norm_num [stage7_eval, scalarS, f11, A11, K11, f7_val, posPart, min_def, max_def, Finset.sum_Icc_succ_top]

theorem f7_eq_stage7_5 : stage7_eval 5 = f7_val 5 := by
  norm_num [stage7_eval, scalarS, f11, A11, K11, f7_val, posPart, min_def, max_def, Finset.sum_Icc_succ_top]

theorem f7_eq_stage7_6 : stage7_eval 6 = f7_val 6 := by
  norm_num [stage7_eval, scalarS, f11, A11, K11, f7_val, posPart, min_def, max_def, Finset.sum_Icc_succ_top]

theorem beta_pos : ∀ t ∈ Finset.Icc 1 5, 0 < beta_val t := by
  intro t ht
  fin_cases ht <;> norm_num [beta_val]

theorem f7_abel_identity : ∀ k ∈ Finset.Icc 1 6,
    f7_val k = f7_val 1 + ∑ t ∈ Finset.Icc 1 5, beta_val t * posPart ((k : ℚ) - (t : ℚ)) := by
  intro k hk
  fin_cases hk <;> norm_num [f7_val, beta_val, posPart, max_def, Finset.sum_Icc_succ_top]

def sup0_w : List ℤ := [62500000, 71428572, 71428571, 35714286, 53571429, 71428571, 62500000, 53571429, 62500000, 62500000, 35714286, 44642857, 71428571, 62500000, 44642857, 71428571, 62500000]
theorem sup0_weights_ok : (∀ x ∈ sup0_w, 0 < x) ∧ sup0_w.sum = (1000000000 : ℤ) := by
  refine ⟨by intro x hx; simp [sup0_w] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, by norm_num [sup0_w]⟩

theorem sup0_ub_lt_one :
    f7_val 1 + (beta_val 1 * (1392857146 : ℚ) + beta_val 2 * (607142859 : ℚ) + beta_val 3 * (285714287 : ℚ) + beta_val 4 * (142857144 : ℚ) + beta_val 5 * (71428572 : ℚ)) / (1000000000 : ℚ) < 1 := by
  norm_num [f7_val, beta_val]

def sup1_w : List ℤ := [69148938, 69148936, 47872340, 63829787, 69148936, 63829787, 69148936, 69148936, 37234043, 58510638, 63829787, 69148936, 69148936, 63829787, 26595745, 69148936, 21276596]
theorem sup1_weights_ok : (∀ x ∈ sup1_w, 0 < x) ∧ sup1_w.sum = (1000000000 : ℤ) := by
  refine ⟨by intro x hx; simp [sup1_w] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, by norm_num [sup1_w]⟩

theorem sup1_ub_lt_one :
    f7_val 1 + (beta_val 1 * (1297872344 : ℚ) + beta_val 2 * (563829792 : ℚ) + beta_val 3 * (281914893 : ℚ) + beta_val 4 * (138297876 : ℚ) + beta_val 5 * (69148938 : ℚ)) / (1000000000 : ℚ) < 1 := by
  norm_num [f7_val, beta_val]

def sup2_w : List ℤ := [63829787, 69148938, 69148936, 47872340, 69148936, 63829787, 58510638, 69148936, 37234043, 69148936, 63829787, 26595745, 69148936, 63829787, 69148936, 69148936, 21276596]
theorem sup2_weights_ok : (∀ x ∈ sup2_w, 0 < x) ∧ sup2_w.sum = (1000000000 : ℤ) := by
  refine ⟨by intro x hx; simp [sup2_w] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, by norm_num [sup2_w]⟩

theorem sup2_ub_lt_one :
    f7_val 1 + (beta_val 1 * (1297872344 : ℚ) + beta_val 2 * (563829792 : ℚ) + beta_val 3 * (281914893 : ℚ) + beta_val 4 * (138297876 : ℚ) + beta_val 5 * (69148938 : ℚ)) / (1000000000 : ℚ) < 1 := by
  norm_num [f7_val, beta_val]

def sup3_w : List ℤ := [59701493, 74626861, 74626866, 59701493, 74626866, 59701493, 74626866, 59701493, 59701493, 59701493, 74626866, 59701493, 44776119, 59701493, 44776119, 59701493]
theorem sup3_weights_ok : (∀ x ∈ sup3_w, 0 < x) ∧ sup3_w.sum = (1000000000 : ℤ) := by
  refine ⟨by intro x hx; simp [sup3_w] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, by norm_num [sup3_w]⟩

theorem sup3_ub_lt_one :
    f7_val 1 + (beta_val 1 * (1328358216 : ℚ) + beta_val 2 * (611940303 : ℚ) + beta_val 3 * (298507465 : ℚ) + beta_val 4 * (149253732 : ℚ) + beta_val 5 * (74626866 : ℚ)) / (1000000000 : ℚ) < 1 := by
  norm_num [f7_val, beta_val]

def sup4_w : List ℤ := [59829060, 76923076, 51282051, 59829060, 76923077, 59829060, 76923077, 59829060, 76923077, 59829060, 59829060, 59829060, 51282051, 59829060, 51282051, 59829060]
theorem sup4_weights_ok : (∀ x ∈ sup4_w, 0 < x) ∧ sup4_w.sum = (1000000000 : ℤ) := by
  refine ⟨by intro x hx; simp [sup4_w] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, by norm_num [sup4_w]⟩

theorem sup4_ub_lt_one :
    f7_val 1 + (beta_val 1 * (1333333335 : ℚ) + beta_val 2 * (615384617 : ℚ) + beta_val 3 * (299145300 : ℚ) + beta_val 4 * (153846154 : ℚ) + beta_val 5 * (76923077 : ℚ)) / (1000000000 : ℚ) < 1 := by
  norm_num [f7_val, beta_val]

def sup5_w : List ℤ := [37593985, 71428577, 56390977, 71428571, 56390977, 71428571, 71428571, 71428571, 56390977, 63909774, 71428571, 71428571, 71428571, 63909774, 37593985, 56390977]
theorem sup5_weights_ok : (∀ x ∈ sup5_w, 0 < x) ∧ sup5_w.sum = (1000000000 : ℤ) := by
  refine ⟨by intro x hx; simp [sup5_w] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, by norm_num [sup5_w]⟩

theorem sup5_ub_lt_one :
    f7_val 1 + (beta_val 1 * (1289473701 : ℚ) + beta_val 2 * (609022577 : ℚ) + beta_val 3 * (304511276 : ℚ) + beta_val 4 * (142857154 : ℚ) + beta_val 5 * (71428577 : ℚ)) / (1000000000 : ℚ) < 1 := by
  norm_num [f7_val, beta_val]

theorem zero7k_spine_complete :
    (∀ t ∈ Finset.Icc 1 5, 0 < beta_val t) ∧
    (∀ k ∈ Finset.Icc 1 6, stage7_eval k = f7_val k) ∧
    (∀ k ∈ Finset.Icc 1 6, f7_val k = f7_val 1 + ∑ t ∈ Finset.Icc 1 5, beta_val t * posPart ((k : ℚ) - (t : ℚ))) ∧
    (sup0_w.sum = (1000000000 : ℤ) ∧ sup1_w.sum = (1000000000 : ℤ) ∧ sup2_w.sum = (1000000000 : ℤ) ∧
     sup3_w.sum = (1000000000 : ℤ) ∧ sup4_w.sum = (1000000000 : ℤ) ∧ sup5_w.sum = (1000000000 : ℤ)) ∧
    ((f7_val 1 + (beta_val 1 * (1392857146 : ℚ) + beta_val 2 * (607142859 : ℚ) + beta_val 3 * (285714287 : ℚ) + beta_val 4 * (142857144 : ℚ) + beta_val 5 * (71428572 : ℚ)) / (1000000000 : ℚ) < 1) ∧
     (f7_val 1 + (beta_val 1 * (1297872344 : ℚ) + beta_val 2 * (563829792 : ℚ) + beta_val 3 * (281914893 : ℚ) + beta_val 4 * (138297876 : ℚ) + beta_val 5 * (69148938 : ℚ)) / (1000000000 : ℚ) < 1) ∧
     (f7_val 1 + (beta_val 1 * (1297872344 : ℚ) + beta_val 2 * (563829792 : ℚ) + beta_val 3 * (281914893 : ℚ) + beta_val 4 * (138297876 : ℚ) + beta_val 5 * (69148938 : ℚ)) / (1000000000 : ℚ) < 1) ∧
     (f7_val 1 + (beta_val 1 * (1328358216 : ℚ) + beta_val 2 * (611940303 : ℚ) + beta_val 3 * (298507465 : ℚ) + beta_val 4 * (149253732 : ℚ) + beta_val 5 * (74626866 : ℚ)) / (1000000000 : ℚ) < 1) ∧
     (f7_val 1 + (beta_val 1 * (1333333335 : ℚ) + beta_val 2 * (615384617 : ℚ) + beta_val 3 * (299145300 : ℚ) + beta_val 4 * (153846154 : ℚ) + beta_val 5 * (76923077 : ℚ)) / (1000000000 : ℚ) < 1) ∧
     (f7_val 1 + (beta_val 1 * (1289473701 : ℚ) + beta_val 2 * (609022577 : ℚ) + beta_val 3 * (304511276 : ℚ) + beta_val 4 * (142857154 : ℚ) + beta_val 5 * (71428577 : ℚ)) / (1000000000 : ℚ) < 1)) := by
  refine ⟨beta_pos, ?_, f7_abel_identity, ?_, ⟨sup0_ub_lt_one, sup1_ub_lt_one, sup2_ub_lt_one, sup3_ub_lt_one, sup4_ub_lt_one, sup5_ub_lt_one⟩⟩
  · intro k hk
    fin_cases hk
    · exact f7_eq_stage7_1
    · exact f7_eq_stage7_2
    · exact f7_eq_stage7_3
    · exact f7_eq_stage7_4
    · exact f7_eq_stage7_5
    · exact f7_eq_stage7_6
  · exact ⟨sup0_weights_ok.2, sup1_weights_ok.2, sup2_weights_ok.2, sup3_weights_ok.2, sup4_weights_ok.2, sup5_weights_ok.2⟩

end Zero7KSpine

#print axioms Zero7KSpine.prop_C1_step_monotone
#print axioms Zero7KSpine.prop_C2_p7_weights_pos_and_moments
#print axioms Zero7KSpine.prop_B2_far_tail_constants
#print axioms Zero7KSpine.zero7k_spine_complete
