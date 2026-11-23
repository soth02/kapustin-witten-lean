import Controls268
/-! Review 268 RV1 (reviewer-owned): `Xlam 0 λ` contains a torus field that jumps across the seam `x₀ = ±3`:
the extension of a bump centred ON the face `x₀ = 3`. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWMW268Seam
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268W KWMW268N

noncomputable def c1 : Point := fun i => if i = 0 then 3 else if i = 3 then 11/30 else 0
noncomputable def bs : ContDiffBump c1 := ⟨1/80, 1/40, by norm_num, by norm_num⟩
noncomputable def G : Point → KWA1BackgroundInteraction.State := fun p => (bs p • E, (0 : Field) p)

theorem G_contDiff : ContDiff ℝ 1 G := (bs.contDiff.smul contDiff_const).prodMk contDiff_const

theorem near {p : Point} (h : p ∈ closedBall c1 (1/40)) (i : Fin 4) : |p i - c1 i| ≤ 1/40 := by
  have := dist_le_pi_dist p c1 i
  rw [Real.dist_eq] at this
  exact this.trans (mem_closedBall.mp h)

theorem G_zero {p : Point} (h : p ∉ closedBall c1 (1/40)) : G p = 0 := by
  have : bs p = 0 := by
    apply Function.nmem_support.mp
    rw [ContDiffBump.support_eq]
    exact fun hb => h (ball_subset_closedBall hb)
  simp [G, this]

theorem G_tsupport : tsupport G ⊆ closedBall c1 (1/40) :=
  closure_minimal (fun p hp => by by_contra hb; exact hp (G_zero hb)) isClosed_ball

theorem Q0box_open (k : ℕ) : IsOpen (Q0box k) := by
  have h1 : IsOpen {p : Point | ∀ j : Fin 3, -a k < p (Fin.castSucc j) ∧ p (Fin.castSucc j) < a k} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (continuous_apply _)).inter (isOpen_lt (continuous_apply _) continuous_const)
  exact h1.inter ((isOpen_lt continuous_const (continuous_apply 3)).inter
    (isOpen_lt (continuous_apply 3) continuous_const))

/-- The seam field `u := ext (G|halfSpace)`: a torus field whose realization is `G` on the chart cube. -/
noncomputable def u : MState 0 := ext268 0 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) G)

theorem Tu_eq {p : Point} (hp : p ∈ Q0box 0) : T268 0 u p = G p := KWMW268C.realize_local 0 _ p hp ▸ by
  simp [KWReal196.cutR, if_pos (show p ∈ halfSpace from hp.2.1)]

theorem Tu_ev {p : Point} (hp : p ∈ Q0box 0) : T268 0 u =ᶠ[𝓝 p] G :=
  Filter.eventually_of_mem ((Q0box_open 0).mem_nhds hp) fun q hq => Tu_eq hq

noncomputable def J3 (p : Point) : ℝ := scaledJet G p

theorem J3_zero {p : Point} (h : p ∉ closedBall c1 (1/40)) : J3 p = 0 := by
  have h2 : fderiv ℝ G p = 0 := by
    by_contra hne; exact h (G_tsupport (support_fderiv_subset ℝ hne))
  simp [J3, scaledJet, G_zero h, h2]

theorem J3_cont : Continuous J3 := by
  have hc := G_contDiff.continuous
  have hd : Continuous (fderiv ℝ G) := G_contDiff.continuous_fderiv le_rfl
  have hr : Continuous fun p : Point => rS (p 3) := (rS_contDiff (n := 0)).continuous.comp (continuous_apply 3)
  unfold J3 scaledJet
  exact (hc.norm.pow 2).add (continuous_finset_sum _ fun axis _ =>
    ((hr.smul (hd.clm_apply continuous_const)).norm.pow 2))

theorem y_bounds {p : Point} (h : p ∈ closedBall c1 (1/40)) : 1/4 ≤ p 3 ∧ p 3 ≤ 2 := by
  have h3 := near h 3
  have e3 : c1 3 = 11/30 := by simp [c1]
  rw [e3, abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

theorem dens_box (lam : ℝ) {p : Point} (hp : p ∈ Q0box 0) :
    weightedDensity lam (T268 0 u) p = (max (p 3) (1/4)) ^ (-2 * lam - 1) * J3 p := by
  unfold weightedDensity scaledJet
  rw [Tu_eq hp, (Tu_ev hp).fderiv_eq]
  show rS (p 3) ^ (-2 * lam - 1) * J3 p = _
  by_cases h : p ∈ closedBall c1 (1/40)
  · obtain ⟨hy, hy2⟩ := y_bounds h
    rw [rS_lo hy2, max_eq_left hy]
  · rw [J3_zero h]; simp

/-- RV1 (a): the seam field lies in the producer's `Xlam 0 λ`. -/
theorem u_in_Xlam (lam : ℝ) : u ∈ Xlam 0 lam := by
  refine ⟨?_, ?_⟩
  · exact fun p hp => ((G_contDiff.differentiable le_rfl) p).differentiableWithinAt.congr
      (fun q hq => Tu_eq hq) (Tu_eq hp)
  · have hw : Continuous fun p : Point => (max (p 3) (1/4)) ^ (-2 * lam - 1) :=
      ((continuous_apply 3).max continuous_const).rpow_const fun p =>
        Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
    have hcpt : HasCompactSupport J3 :=
      HasCompactSupport.intro (isCompact_closedBall c1 (1/40)) fun p hp => J3_zero hp
    have hi : Integrable (fun p : Point => (max (p 3) (1/4)) ^ (-2 * lam - 1) * J3 p) :=
      (hw.mul J3_cont).integrable_of_hasCompactSupport hcpt.mul_left
    rw [setLIntegral_congr_fun (Q0box_open 0).measurableSet (Eventually.of_forall fun p hp => by
      rw [dens_box lam hp])]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hi.lintegral_lt_top

/-- Torus points on the two sides of the seam `x₀ = ±3` at tangential distance `2ε`. -/
noncomputable def mPlus (ε : ℝ) : MPt 0 :=
  (fun j => (((if (j : ℕ) = 0 then 3 - ε else 0 : ℝ)) : AddCircle (2 * a 0)), ⟨11/30, by norm_num, by norm_num⟩)
noncomputable def mMinus (ε : ℝ) : MPt 0 :=
  (fun j => (((if (j : ℕ) = 0 then -3 + ε else 0 : ℝ)) : AddCircle (2 * a 0)), ⟨11/30, by norm_num, by norm_num⟩)

theorem a0 : a 0 = 3 := by simp [a]

/-- The two points differ by the tangential translation `2ε` in `x₀` on the torus. -/
theorem minus_eq_shift (ε : ℝ) :
    (mMinus ε).1 0 = (mPlus ε).1 0 + ((2 * ε : ℝ) : AddCircle (2 * a 0)) := by
  simp only [mMinus, mPlus, Fin.val_zero, if_true]
  rw [← AddCircle.coe_add, a0]
  rw [show (3 - ε + 2 * ε : ℝ) = (-3 + ε) + 2 * 3 by ring, ← a0, AddCircle.coe_add_period]

theorem chart_plus {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/80) :
    chart 0 (mPlus ε) = fun i => if i = 0 then 3 - ε else if i = 3 then 11/30 else 0 := by
  funext i
  unfold chart
  by_cases hi : (i : ℕ) < 3
  · rw [dif_pos hi]
    by_cases hz : (i : ℕ) = 0
    · have hx : (3 - ε : ℝ) ∈ Ico (-a 0) (-a 0 + 2 * a 0) := by rw [a0]; constructor <;> linarith
      have hi0 : i = 0 := Fin.ext hz
      simp only [mPlus, hz, if_true]
      rw [equivIco_coe 0 hx, if_pos hi0]
    · have hx : (0 : ℝ) ∈ Ico (-a 0) (-a 0 + 2 * a 0) := by rw [a0]; constructor <;> norm_num
      have hi0 : i ≠ 0 := fun e => hz (by rw [e]; rfl)
      have hi3 : i ≠ 3 := fun e => by subst e; exact absurd hi (by decide)
      simp only [mPlus, hz, if_false]
      rw [equivIco_coe 0 hx, if_neg hi0, if_neg hi3]
  · rw [dif_neg hi]
    have : i = 3 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
    subst this; rw [if_neg (by decide), if_pos rfl]; rfl

theorem chart_minus {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/80) :
    chart 0 (mMinus ε) = fun i => if i = 0 then -3 + ε else if i = 3 then 11/30 else 0 := by
  funext i
  unfold chart
  by_cases hi : (i : ℕ) < 3
  · rw [dif_pos hi]
    by_cases hz : (i : ℕ) = 0
    · have hx : (-3 + ε : ℝ) ∈ Ico (-a 0) (-a 0 + 2 * a 0) := by rw [a0]; constructor <;> linarith
      have hi0 : i = 0 := Fin.ext hz
      simp only [mMinus, hz, if_true]
      rw [equivIco_coe 0 hx, if_pos hi0]
    · have hx : (0 : ℝ) ∈ Ico (-a 0) (-a 0 + 2 * a 0) := by rw [a0]; constructor <;> norm_num
      have hi0 : i ≠ 0 := fun e => hz (by rw [e]; rfl)
      have hi3 : i ≠ 3 := fun e => by subst e; exact absurd hi (by decide)
      simp only [mMinus, hz, if_false]
      rw [equivIco_coe 0 hx, if_neg hi0, if_neg hi3]
  · rw [dif_neg hi]
    have : i = 3 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
    subst this; rw [if_neg (by decide), if_pos rfl]; rfl

/-- RV1 (b): just inside the face `x₀ = 3` the seam field equals `(E, 0)`; just across the seam it is `0`. -/
theorem u_jumps {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/80) : u (mPlus ε) ≠ 0 ∧ u (mMinus ε) = 0 := by
  have hyp : ∀ q : Point, q 3 = 11/30 → q ∈ halfSpace := fun q hq => by show (0:ℝ) < q 3; rw [hq]; norm_num
  constructor
  · simp only [u, ext268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply]
    rw [chart_plus h0 h1]
    have hq := hyp (fun i => if i = 0 then 3 - ε else if i = 3 then 11/30 else 0) (by simp)
    rw [KWReal196.cutR_apply halfSpace _ _ _ hq, one_smul, KWReal196.cutR_apply halfSpace _ G _ hq, one_smul]
    have hb : bs (fun i => if i = 0 then 3 - ε else if i = 3 then 11/30 else 0) = 1 := by
      apply bs.one_of_mem_closedBall
      rw [mem_closedBall, dist_pi_le_iff (by norm_num [bs])]
      intro i; rw [Real.dist_eq]; fin_cases i <;> simp [c1, bs, abs_of_pos h0] <;> linarith
    intro h
    apply E_ne
    have := congrArg Prod.fst h
    simpa [G, hb] using this
  · simp only [u, ext268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply]
    rw [chart_minus h0 h1]
    have hq := hyp (fun i => if i = 0 then -3 + ε else if i = 3 then 11/30 else 0) (by simp)
    rw [KWReal196.cutR_apply halfSpace _ _ _ hq, one_smul, KWReal196.cutR_apply halfSpace _ G _ hq, one_smul]
    apply G_zero
    intro hb
    have := near hb 0
    simp [c1] at this
    rw [abs_le] at this; linarith [this.1]

end KWMW268Seam
