import PhysicalConvex

namespace PhysicalConvex

variable {τ ι η σ ζ : Type*}

def gate (w : τ → ℚ) (a : τ → Bool) (i : τ) : ℚ := if a i then w i else 0

theorem gate_nonneg (w : τ → ℚ) (hw : ∀ i, 0 ≤ w i) (a : τ → Bool) :
    ∀ i, 0 ≤ gate w a i := by
  intro i
  unfold gate
  split <;> simp [hw]

theorem gate_swap (rows : List τ) (w : τ → ℚ)
    (f : τ → ι → Bool) (g : τ → η → Bool) (x : ι) (y : η) :
    score (gate w (fun i => f i x)) g rows y = score (gate w (fun i => g i y)) f rows x := by
  induction rows with
  | nil => rfl
  | cons i tail ih =>
    cases hf : f i x <;> cases hg : g i y <;> simp [gate,score,hf,hg,ih]

theorem score_perm (w : τ → ℚ) (f : τ → ι → Bool) (x : ι) {l r : List τ} (p : l.Perm r) :
    score w f l x = score w f r x := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [score,ih]
  | swap i j tail => simp only [score]; ring
  | trans p q hp hq => exact hp.trans hq

variable [Fintype ι] [Fintype η] [Fintype σ] [Fintype ζ]

theorem expect_mono (μ : ι → ℚ) (hμ : ∀ x, 0 ≤ μ x) {f g : ι → ℚ} (h : ∀ x, f x ≤ g x) :
    expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x)

theorem swap_expect (μ : ι → ℚ) (ν : η → ℚ) (F : ι → η → ℚ) :
    expect μ (fun x => expect ν (F x)) = expect ν (fun y => expect μ (fun x => F x y)) := by
  simp only [expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Peel the current axis after the remaining axes have been compared. Physical tail masses
and events may depend on the current physical coordinate. The auxiliary tail is fixed. -/
theorem replace_prefix
    (μ : ι → ℚ) (ν : η → ℚ) (μTail : ι → σ → ℚ) (νTail : ζ → ℚ)
    (hμ : ∀ x, 0 ≤ μ x) (hνTail : ∀ y, 0 ≤ νTail y)
    (normμ : (∑ x, μ x) = 1) (normν : (∑ y, ν y) = 1)
    (d s : ℚ) (w : τ → ℚ) (hw : ∀ i, 0 ≤ w i)
    (f : τ → ι → Bool) (g : τ → η → Bool)
    (fTail : ι → τ → σ → Bool) (gTail : τ → ζ → Bool)
    (rows sorted : List τ) (perm : rows.Perm sorted)
    (marg : ∀ i ∈ sorted, prob μ (f i) ≤ prob ν (g i))
    (nest : sorted.Pairwise (fun i j => ∀ y, g j y = true → g i y = true))
    (tailBound : ∀ x (v : τ → ℚ), (∀ i, 0 ≤ v i) →
      expect (μTail x) (fun z => hinge d (s+score v (fTail x) rows z)) ≤
        expect νTail (fun z => hinge d (s+score v gTail rows z))) :
    expect μ (fun x => expect (μTail x) (fun z =>
      hinge d (s+score (gate w (fun i => f i x)) (fTail x) rows z))) ≤
    expect ν (fun y => expect νTail (fun z =>
      hinge d (s+score (gate w (fun i => g i y)) gTail rows z))) := by
  apply (expect_mono μ hμ (fun x => tailBound x _ (gate_nonneg _ hw _))).trans
  rw [swap_expect μ νTail,swap_expect ν νTail]
  apply expect_mono νTail hνTail
  intro z
  let v := gate w (fun i => gTail i z)
  have hp := replace_axis μ ν hμ normμ normν d s v (gate_nonneg _ hw _) f g sorted marg nest
  have left (x : ι) : score (gate w (fun i => f i x)) gTail rows z = score v f sorted x :=
    (gate_swap rows w f gTail x z).trans (score_perm _ _ _ perm)
  have right (y : η) : score (gate w (fun i => g i y)) gTail rows z = score v g sorted y :=
    (gate_swap rows w g gTail y z).trans (score_perm _ _ _ perm)
  simpa only [left,right] using hp

end PhysicalConvex

#print axioms PhysicalConvex.replace_prefix
