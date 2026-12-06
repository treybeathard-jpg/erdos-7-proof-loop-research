import Mathlib.Tactic

namespace F343Spine

def posPart (x : ℚ) : ℚ := max x 0

def u17 (n : ℕ) : ℚ :=
  if n = 1 then (789337471364386837953 : ℚ) / 1000000000000000000000000 else
  if n = 2 then (701096491716469541647 : ℚ) / 50000000000000000000000 else
  if n = 3 then (34393973224981645842749 : ℚ) / 500000000000000000000000 else
  if n = 4 then (212144616614800208284959 : ℚ) / 1000000000000000000000000 else
  if n = 5 then (108455735306413306905619 : ℚ) / 200000000000000000000000 else
  if n = 6 then (930878819464112665649939 : ℚ) / 1000000000000000000000000 else
  if n = 7 then (786162251509097326597759 : ℚ) / 500000000000000000000000 else
  if n = 8 then (1121400084224891626893617 : ℚ) / 500000000000000000000000 else
  if n = 9 then (1550048872034959997830821 : ℚ) / 500000000000000000000000 else
  if n = 10 then (4032419355691115426092453 : ℚ) / 1000000000000000000000000 else
  if n = 11 then (5001713768517459167488393 : ℚ) / 1000000000000000000000000 else
  if n = 12 then (3000516397248394586358539 : ℚ) / 500000000000000000000000 else
  if n = 13 then (7230371210582052099450791 : ℚ) / 1000000000000000000000000 else
  if n = 14 then (8477575864348607893081213 : ℚ) / 1000000000000000000000000 else
  if n = 15 then (4871930268497845864054553 : ℚ) / 500000000000000000000000 else
  if n = 16 then (11035547039800925497100303 : ℚ) / 1000000000000000000000000 else
  if n = 17 then (12509746163336116203699649 : ℚ) / 1000000000000000000000000 else
  if n = 18 then (279926666218216460413199 : ℚ) / 20000000000000000000000 else
  if n = 20 then (17186869553848319626371207 : ℚ) / 1000000000000000000000000 else
  if n = 22 then (2049239022979911068741771 : ℚ) / 100000000000000000000000 else
  if n = 24 then (190944520140104874292821 : ℚ) / 8000000000000000000000 else
  if n = 26 then (1109102573348813533387757 : ℚ) / 40000000000000000000000 else
  if n = 28 then (7909809546695481216102049 : ℚ) / 250000000000000000000000 else
  if n = 30 then (35606718775178406853303671 : ℚ) / 1000000000000000000000000 else
  if n = 32 then (7930701581005805386658257 : ℚ) / 200000000000000000000000 else
  if n = 34 then (44117005636594682608064533 : ℚ) / 1000000000000000000000000 else
  if n = 36 then (48616918976329852284087159 : ℚ) / 1000000000000000000000000 else
  if n = 40 then (58099293658745202480870633 : ℚ) / 1000000000000000000000000 else
  if n = 44 then (6794206287926836431825071 : ℚ) / 100000000000000000000000 else
  if n = 48 then (15598279409458358210629199 : ℚ) / 200000000000000000000000 else
  if n = 52 then (17823439848877921261467233 : ℚ) / 200000000000000000000000 else
  if n = 56 then (100435421929174838550955759 : ℚ) / 1000000000000000000000000 else
  if n = 60 then (55980863297112751285716801 : ℚ) / 500000000000000000000000 else
  if n = 64 then (30941754472985610710093319 : ℚ) / 250000000000000000000000 else
  if n = 68 then (136513371136472065448914849 : ℚ) / 1000000000000000000000000 else
  if n = 72 then (14942993602594172415628073 : ℚ) / 100000000000000000000000 else
  0

def scalarS (p : ℕ) (delta : ℚ) (n : ℕ) (v0 v1 : ℚ) : ℚ :=
  let a : ℚ := (n : ℚ) / (p : ℚ)
  let c : ℚ := 1 / (1 - delta)
  let g : ℚ := c * max (a - delta) 0
  let kap : ℚ := 1 / (1 - min a delta)
  let V : ℚ → ℚ := fun rho => (1 - rho / (p : ℚ)) * v0 + (rho / (p : ℚ)) * v1
  let vc : ℚ := V c
  if kap = c then g + vc else g + max (V kap) (vc - (c - kap) / c)

def f13 (n : ℕ) : ℚ :=
  scalarS 13 (4 / 13 : ℚ) n (u17 n) (u17 (2 * n))

def f11 (k : ℕ) : ℚ :=
  scalarS 11 (3 / 11 : ℚ) k (f13 k) (f13 (2 * k))

def beta (t : ℕ) : ℚ :=
  if t = 1 then f11 2 - f11 1 else f11 (t + 1) - 2 * f11 t + f11 (t - 1)

def psi (j k t : ℕ) : ℚ :=
  match j with
  | 0 => 3 * posPart (2 * (k : ℚ) - (t : ℚ)) + (1 / 3 : ℚ) * posPart (3 * (k : ℚ) - (t : ℚ))
      - 7 * posPart ((k : ℚ) - (t : ℚ))
  | 1 => 3 * posPart (2 * (k : ℚ) - (t : ℚ)) + (1 / 3 : ℚ) * posPart (3 * (k : ℚ) - (t : ℚ))
  | _ => (1 / 3 : ℚ) * posPart (3 * (k : ℚ) - (t : ℚ))

theorem prop_C1_step_monotone
    (p : ℚ) (hp : 3 ≤ p) (δ ρ F0 F1 u0 u1 : ℚ)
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

theorem f11_eq_1 : f11 1 = (431741769294103757224279 : ℚ) / 88000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_2 : f11 2 = (34354864996016405258484907 : ℚ) / 445500000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_3 : f11 3 = (252128764765465189300789423 : ℚ) / 720000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_4 : f11 4 = (23185882698992161989288839 : ℚ) / 24000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_5 : f11 5 = (69520382887505388475665661 : ℚ) / 36000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_6 : f11 6 = (215012770824955256153755379 : ℚ) / 72000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_7 : f11 7 = (34872560924558882648841711 : ℚ) / 8000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_8 : f11 8 = (207891761467615385800940467 : ℚ) / 36000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_9 : f11 9 = (535167392307907717351038361 : ℚ) / 72000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_10 : f11 10 = (36817656715842914485423117 : ℚ) / 4000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_11 : f11 11 = (12412873240050511531388537 : ℚ) / 1125000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_12 : f11 12 = (464535104400904312012170869 : ℚ) / 36000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_13 : f11 13 = (45205477168449566620707889 : ℚ) / 3000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_14 : f11 14 = (1242768243134425753529626627 : ℚ) / 72000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_15 : f11 15 = (155857633143740038016122067 : ℚ) / 8000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_16 : f11 16 = (1565560270696229674677359519 : ℚ) / 72000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_17 : f11 17 = (436453560208053702994265797 : ℚ) / 18000000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_eq_18 : f11 18 = (385495677216379119514909063 : ℚ) / 14400000000000000000000000 := by
  norm_num [f11, f13, u17, scalarS, max_def, min_def]

theorem f11_strict_mono : ∀ k ∈ Finset.Icc 1 17, f11 k < f11 (k + 1) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hk2⟩
  interval_cases k
  · rw [f11_eq_1, f11_eq_2]; norm_num
  · rw [f11_eq_2, f11_eq_3]; norm_num
  · rw [f11_eq_3, f11_eq_4]; norm_num
  · rw [f11_eq_4, f11_eq_5]; norm_num
  · rw [f11_eq_5, f11_eq_6]; norm_num
  · rw [f11_eq_6, f11_eq_7]; norm_num
  · rw [f11_eq_7, f11_eq_8]; norm_num
  · rw [f11_eq_8, f11_eq_9]; norm_num
  · rw [f11_eq_9, f11_eq_10]; norm_num
  · rw [f11_eq_10, f11_eq_11]; norm_num
  · rw [f11_eq_11, f11_eq_12]; norm_num
  · rw [f11_eq_12, f11_eq_13]; norm_num
  · rw [f11_eq_13, f11_eq_14]; norm_num
  · rw [f11_eq_14, f11_eq_15]; norm_num
  · rw [f11_eq_15, f11_eq_16]; norm_num
  · rw [f11_eq_16, f11_eq_17]; norm_num
  · rw [f11_eq_17, f11_eq_18]; norm_num

theorem beta_eq_1 : beta 1 = (514706756623440079800591913 : ℚ) / 7128000000000000000000000000 := by
  have h : beta 1 = f11 2 - f11 1 := by norm_num [beta]
  rw [h, f11_eq_2, f11_eq_1]
  norm_num

theorem beta_eq_2 : beta 2 = (14316901746184028101414648627 : ℚ) / 71280000000000000000000000000 := by
  have h : beta 2 = f11 3 - 2 * f11 2 + f11 1 := by norm_num [beta]
  rw [h, f11_eq_3, f11_eq_2, f11_eq_1]
  norm_num

theorem beta_eq_3 : beta 3 = (6109338647951809616997282799 : ℚ) / 17820000000000000000000000000 := by
  have h : beta 3 = f11 4 - 2 * f11 3 + f11 2 := by norm_num [beta]
  rw [h, f11_eq_4, f11_eq_3, f11_eq_2]
  norm_num

theorem beta_eq_4 : beta 4 = (27931495619560359939641367 : ℚ) / 80000000000000000000000000 := by
  have h : beta 4 = f11 5 - 2 * f11 4 + f11 3 := by norm_num [beta]
  rw [h, f11_eq_5, f11_eq_4, f11_eq_3]
  norm_num

theorem beta_eq_5 : beta 5 = (1622221842977547054739813 : ℚ) / 18000000000000000000000000 := by
  have h : beta 5 = f11 6 - 2 * f11 5 + f11 4 := by norm_num [beta]
  rw [h, f11_eq_6, f11_eq_5, f11_eq_4]
  norm_num

theorem beta_eq_6 : beta 6 = (22868272446130208483395963 : ℚ) / 72000000000000000000000000 := by
  have h : beta 6 = f11 7 - 2 * f11 6 + f11 5 := by norm_num [beta]
  rw [h, f11_eq_7, f11_eq_6, f11_eq_5]
  norm_num

theorem beta_eq_7 : beta 7 = (618039423625228015297103 : ℚ) / 14400000000000000000000000 := by
  have h : beta 7 = f11 8 - 2 * f11 7 + f11 6 := by norm_num [beta]
  rw [h, f11_eq_8, f11_eq_7, f11_eq_6]
  norm_num

theorem beta_eq_8 : beta 8 = (1454449563206343165570991 : ℚ) / 6000000000000000000000000 := by
  have h : beta 8 = f11 9 - 2 * f11 8 + f11 7 := by norm_num [beta]
  rw [h, f11_eq_9, f11_eq_8, f11_eq_7]
  norm_num

theorem beta_eq_9 : beta 9 = (1361093200764632939570053 : ℚ) / 12000000000000000000000000 := by
  have h : beta 9 = f11 10 - 2 * f11 9 + f11 8 := by norm_num [beta]
  rw [h, f11_eq_10, f11_eq_9, f11_eq_8]
  norm_num

theorem beta_eq_10 : beta 10 = (1385212633598511294890839 : ℚ) / 24000000000000000000000000 := by
  have h : beta 10 = f11 11 - 2 * f11 10 + f11 9 := by norm_num [beta]
  rw [h, f11_eq_11, f11_eq_10, f11_eq_9]
  norm_num

theorem beta_eq_11 : beta 11 = (81673748903211354006253 : ℚ) / 2000000000000000000000000 := by
  have h : beta 11 = f11 12 - 2 * f11 11 + f11 10 := by norm_num [beta]
  rw [h, f11_eq_12, f11_eq_11, f11_eq_10]
  norm_num

theorem beta_eq_12 : beta 12 = (589303383400141357143673 : ℚ) / 2000000000000000000000000 := by
  have h : beta 12 = f11 13 - 2 * f11 12 + f11 11 := by norm_num [beta]
  rw [h, f11_eq_13, f11_eq_12, f11_eq_11]
  norm_num

theorem beta_eq_13 : beta 13 = (1975547850655179759989693 : ℚ) / 72000000000000000000000000 := by
  have h : beta 13 = f11 14 - 2 * f11 13 + f11 12 := by norm_num [beta]
  rw [h, f11_eq_14, f11_eq_13, f11_eq_12]
  norm_num

theorem beta_eq_14 : beta 14 = (422732813519686796566937 : ℚ) / 14400000000000000000000000 := by
  have h : beta 14 = f11 15 - 2 * f11 14 + f11 13 := by norm_num [beta]
  rw [h, f11_eq_15, f11_eq_14, f11_eq_13]
  norm_num

theorem beta_eq_15 : beta 15 = (48185287388912398613149 : ℚ) / 1200000000000000000000000 := by
  have h : beta 15 = f11 16 - 2 * f11 15 + f11 14 := by norm_num [beta]
  rw [h, f11_eq_16, f11_eq_15, f11_eq_14]
  norm_num

theorem beta_eq_16 : beta 16 = (5804132577805268255814251 : ℚ) / 24000000000000000000000000 := by
  have h : beta 16 = f11 17 - 2 * f11 16 + f11 15 := by norm_num [beta]
  rw [h, f11_eq_17, f11_eq_16, f11_eq_15]
  norm_num

theorem beta_eq_17 : beta 17 = (705087556847824148889229 : ℚ) / 36000000000000000000000000 := by
  have h : beta 17 = f11 18 - 2 * f11 17 + f11 16 := by norm_num [beta]
  rw [h, f11_eq_18, f11_eq_17, f11_eq_16]
  norm_num

private lemma beta_pos_1 : 0 < beta 1 := by
  rw [beta_eq_1]
  norm_num
private lemma beta_pos_2 : 0 < beta 2 := by
  rw [beta_eq_2]
  norm_num
private lemma beta_pos_3 : 0 < beta 3 := by
  rw [beta_eq_3]
  norm_num
private lemma beta_pos_4 : 0 < beta 4 := by
  rw [beta_eq_4]
  norm_num
private lemma beta_pos_5 : 0 < beta 5 := by
  rw [beta_eq_5]
  norm_num
private lemma beta_pos_6 : 0 < beta 6 := by
  rw [beta_eq_6]
  norm_num
private lemma beta_pos_7 : 0 < beta 7 := by
  rw [beta_eq_7]
  norm_num
private lemma beta_pos_8 : 0 < beta 8 := by
  rw [beta_eq_8]
  norm_num
private lemma beta_pos_9 : 0 < beta 9 := by
  rw [beta_eq_9]
  norm_num
private lemma beta_pos_10 : 0 < beta 10 := by
  rw [beta_eq_10]
  norm_num
private lemma beta_pos_11 : 0 < beta 11 := by
  rw [beta_eq_11]
  norm_num
private lemma beta_pos_12 : 0 < beta 12 := by
  rw [beta_eq_12]
  norm_num
private lemma beta_pos_13 : 0 < beta 13 := by
  rw [beta_eq_13]
  norm_num
private lemma beta_pos_14 : 0 < beta 14 := by
  rw [beta_eq_14]
  norm_num
private lemma beta_pos_15 : 0 < beta 15 := by
  rw [beta_eq_15]
  norm_num
private lemma beta_pos_16 : 0 < beta 16 := by
  rw [beta_eq_16]
  norm_num
private lemma beta_pos_17 : 0 < beta 17 := by
  rw [beta_eq_17]
  norm_num

theorem betas_pos : ∀ t ∈ Finset.Icc 1 17, 0 < beta t := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  rcases ht with ⟨ht1, ht2⟩
  interval_cases t
  · exact beta_pos_1
  · exact beta_pos_2
  · exact beta_pos_3
  · exact beta_pos_4
  · exact beta_pos_5
  · exact beta_pos_6
  · exact beta_pos_7
  · exact beta_pos_8
  · exact beta_pos_9
  · exact beta_pos_10
  · exact beta_pos_11
  · exact beta_pos_12
  · exact beta_pos_13
  · exact beta_pos_14
  · exact beta_pos_15
  · exact beta_pos_16
  · exact beta_pos_17
private lemma posPart_double_le (a b t : ℚ) :
    posPart (a + b - t) ≤ (1 / 2 : ℚ) * posPart (2 * a - t) + (1 / 2 : ℚ) * posPart (2 * b - t) := by
  simp only [posPart, max_def]
  split_ifs <;> linarith

private lemma posPart_triple_le (a b c t : ℚ) :
    posPart (a + b + c - t) ≤
      (1 / 3 : ℚ) * posPart (3 * a - t) + (1 / 3 : ℚ) * posPart (3 * b - t)
        + (1 / 3 : ℚ) * posPart (3 * c - t) := by
  simp only [posPart, max_def]
  split_ifs <;> linarith

private lemma posPart_half_le_double (k t : ℚ) (ht : 0 ≤ t) :
    posPart (k - t) ≤ (1 / 2 : ℚ) * posPart (2 * k - t) := by
  simp only [posPart, max_def]
  split_ifs <;> linarith

theorem lemma2_three_level_bound
    (N m k0 k1 k2 t : ℚ)
    (_hN : 8 ≤ N) (hm1 : 1 ≤ m) (hm7 : m ≤ 7)
    (_hk0 : 0 ≤ k0) (_hk1 : 0 ≤ k1) (_hk2 : 0 ≤ k2) (ht : 0 ≤ t) :
    (N - m) * posPart (k0 - t) + (m - 1) * posPart (k0 + k1 - t) + posPart (k0 + k1 + k2 - t) ≤
      (N - 7) * posPart (k0 - t)
        + 3 * posPart (2 * k0 - t) + (1 / 3 : ℚ) * posPart (3 * k0 - t)
        + (3 * posPart (2 * k1 - t) + (1 / 3 : ℚ) * posPart (3 * k1 - t))
        + (1 / 3 : ℚ) * posPart (3 * k2 - t) := by
  have h0 : posPart (k0 - t) ≤ (1 / 2 : ℚ) * posPart (2 * k0 - t) :=
    posPart_half_le_double k0 t ht
  have h12 : posPart (k0 + k1 - t) ≤
      (1 / 2 : ℚ) * posPart (2 * k0 - t) + (1 / 2 : ℚ) * posPart (2 * k1 - t) :=
    posPart_double_le k0 k1 t
  have h123 : posPart (k0 + k1 + k2 - t) ≤
      (1 / 3 : ℚ) * posPart (3 * k0 - t) + (1 / 3 : ℚ) * posPart (3 * k1 - t)
        + (1 / 3 : ℚ) * posPart (3 * k2 - t) :=
    posPart_triple_le k0 k1 k2 t
  have hpos1 : 0 ≤ posPart (2 * k1 - t) := by simp [posPart]
  have h7m : 0 ≤ 7 - m := by linarith
  have hm_sub : 0 ≤ m - 1 := by linarith
  have hmix : (m - 1) * posPart (k0 + k1 - t) ≤
      (m - 1) * ((1 / 2 : ℚ) * posPart (2 * k0 - t) + (1 / 2 : ℚ) * posPart (2 * k1 - t)) :=
    mul_le_mul_of_nonneg_left h12 hm_sub
  have hshift : (7 - m) * posPart (k0 - t) ≤
      (7 - m) * ((1 / 2 : ℚ) * posPart (2 * k0 - t) + (1 / 2 : ℚ) * posPart (2 * k1 - t)) := by
    have : posPart (k0 - t) ≤ (1 / 2 : ℚ) * posPart (2 * k0 - t) + (1 / 2 : ℚ) * posPart (2 * k1 - t) := by
      linarith
    exact mul_le_mul_of_nonneg_left this h7m
  linarith

private lemma psi_nonneg_all (j k t : ℕ) : 0 ≤ psi j k t := by
  cases j with
  | zero =>
    simp only [psi, posPart, max_def]
    split_ifs <;> linarith
  | succ j' =>
    cases j' with
    | zero =>
      simp only [psi, posPart, max_def]
      split_ifs <;> linarith
    | succ _ =>
      simp only [psi, posPart, max_def]
      split_ifs <;> linarith

theorem psi_nonneg :
    ∀ j ∈ ({0, 1, 2} : Finset ℕ), ∀ k ∈ Finset.Icc 1 6, ∀ t ∈ Finset.Icc 0 18, 0 ≤ psi j k t :=
  fun j _ k _ t _ => psi_nonneg_all j k t

private lemma psi_mono_k_all (j k t : ℕ) : psi j k t ≤ psi j (k + 1) t := by
  cases j with
  | zero =>
    simp only [psi, posPart, Nat.cast_add, Nat.cast_one, max_def]
    split_ifs <;> linarith
  | succ j' =>
    cases j' with
    | zero =>
      simp only [psi, posPart, Nat.cast_add, Nat.cast_one, max_def]
      split_ifs <;> linarith
    | succ _ =>
      simp only [psi, posPart, Nat.cast_add, Nat.cast_one, max_def]
      split_ifs <;> linarith

theorem psi_mono_k :
    ∀ j ∈ ({0, 1, 2} : Finset ℕ), ∀ k ∈ Finset.Icc 1 5, ∀ t ∈ Finset.Icc 1 17, psi j k t ≤ psi j (k + 1) t :=
  fun j _ k _ t _ => psi_mono_k_all j k t

theorem lemma3_unit_drop_per_cell
    (N : ℚ) (k0 k1 k2 : ℕ) (hN : 8 ≤ N) (hk0 : 1 ≤ k0) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) :
    (posPart ((k0 : ℚ) - 0) + psi 0 k0 0 / N + psi 1 k1 0 / N + psi 2 k2 0 / N) -
      (posPart ((k0 : ℚ) - 1) + psi 0 k0 1 / N + psi 1 k1 1 / N + psi 2 k2 1 / N) = 1 := by
  have hk0q : (1 : ℚ) ≤ (k0 : ℚ) := by exact_mod_cast hk0
  have hk1q : (1 : ℚ) ≤ (k1 : ℚ) := by exact_mod_cast hk1
  have hk2q : (1 : ℚ) ≤ (k2 : ℚ) := by exact_mod_cast hk2
  have hN0 : N ≠ 0 := by linarith
  simp only [psi, posPart, Nat.cast_zero, Nat.cast_one]
  repeat rw [max_eq_left (by linarith)]
  field_simp [hN0]
  ring

theorem lemma4a_secant
    (A d4 b : ℚ) (hA : 13 ≤ A) (hd0 : 0 ≤ d4) (hd4 : d4 ≤ 4) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    1 / (A - d4 - b) ≤ 1 / A + d4 / (A * (A - 4)) + b / ((A - 4) * (A - 5)) := by
  have hA0 : 0 < A := by linarith
  have hA4 : 0 < A - 4 := by linarith
  have hA5 : 0 < A - 5 := by linarith
  have h1 : 0 < A - d4 - b := by linarith
  have h2 : 0 < A * (A - 4) * (A - 5) := mul_pos (mul_pos hA0 hA4) hA5
  have hcomb : 1 / A + d4 / (A * (A - 4)) + b / ((A - 4) * (A - 5)) =
      ((A - 4) * (A - 5) + d4 * (A - 5) + b * A) / (A * (A - 4) * (A - 5)) := by
    field_simp [hA0.ne', hA4.ne', hA5.ne']
  rw [hcomb, div_le_div_iff₀ h1 h2]
  have hdiff : ((A - 4) * (A - 5) + d4 * (A - 5) + b * A) * (A - d4 - b) -
      1 * (A * (A - 4) * (A - 5)) =
      d4 * (4 - d4) * (A - 5) + b * (A * (1 - b) + (2 * A - 5) * (4 - d4)) := by ring
  have ht1 : 0 ≤ d4 * (4 - d4) * (A - 5) :=
    mul_nonneg (mul_nonneg hd0 (by linarith)) (by linarith)
  have ht2 : 0 ≤ b * (A * (1 - b) + (2 * A - 5) * (4 - d4)) :=
    mul_nonneg hb0 (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith)))
  linarith

theorem lemma4b_telescoping (y : ℚ) (hy : 5 < y) :
    1 / y + 4 / (y * (y - 4)) + 1 / ((y - 4) * (y - 5)) = 1 / (y - 5) := by
  field_simp [show y ≠ 0 by linarith, show y - 4 ≠ 0 by linarith, show y - 5 ≠ 0 by linarith]
  ring

theorem lemma4b_increments_pos_and_sum (A : ℚ) (hA : 20 ≤ A) :
    (0 < 1 / (A - 7) - 1 / A) ∧
    (0 < 1 / ((A - 7) * (A - 11)) - 1 / (A * (A - 4))) ∧
    (0 < 1 / ((A - 11) * (A - 12)) - 1 / ((A - 4) * (A - 5))) ∧
    ((1 / (A - 7) - 1 / A) + 4 * (1 / ((A - 7) * (A - 11)) - 1 / (A * (A - 4))) +
      (1 / ((A - 11) * (A - 12)) - 1 / ((A - 4) * (A - 5))) = 7 / ((A - 12) * (A - 5))) := by
  have hA0 : 0 < A := by linarith
  have hA4 : 0 < A - 4 := by linarith
  have hA5 : 0 < A - 5 := by linarith
  have hA7 : 0 < A - 7 := by linarith
  have hA11 : 0 < A - 11 := by linarith
  have hA12 : 0 < A - 12 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_pos, div_lt_div_iff₀ hA0 hA7]
    linarith
  · rw [sub_pos, div_lt_div_iff₀ (mul_pos hA0 hA4) (mul_pos hA7 hA11)]
    nlinarith
  · rw [sub_pos, div_lt_div_iff₀ (mul_pos hA4 hA5) (mul_pos hA11 hA12)]
    nlinarith
  · field_simp [hA0.ne', hA4.ne', hA5.ne', hA7.ne', hA11.ne', hA12.ne']
    ring

theorem lemma4c_exact_split (N4 b : ℚ) (hN : 9 ≤ N4) (hb : b = 0 ∨ b = 1) :
    1 / (N4 - b) = 1 / N4 + b / (N4 * (N4 - 1)) := by
  rcases hb with rfl | rfl
  · simp
  · field_simp [show N4 ≠ 0 by linarith, show N4 - 1 ≠ 0 by linarith]
    ring

end F343Spine
