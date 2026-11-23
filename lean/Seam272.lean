import Seam268
/-! Job 272: seam-aware MW carriers (repair of review 268 RV1 and RV2).
Choice (first test): lift-on-slab. A torus field `u : MState k` is lifted periodically to `Point` by
`lift k u p = u (proj k p _)` for heights in `[0,4]`; the new carriers add the clause
`DifferentiableOn ℝ (lift k u) Slab` (slab `0 < y < 4`), i.e. differentiability on the interior of `M`,
seam included. The 268 carriers (`Xlam`, `HmuG`, `Kset`) are kept verbatim as a second clause. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWMW272
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268W KWMW268N KWMW268Seam

/-- The open slab `0 < y < 4` (interior of `M` in chart coordinates, all tangential values). -/
def Slab : Set Point := {p | 0 < p 3 ∧ p 3 < 4}

theorem Slab_open : IsOpen Slab :=
  (isOpen_lt continuous_const (continuous_apply 3)).inter (isOpen_lt (continuous_apply 3) continuous_const)

/-- Periodic lift of a torus field to `Point` (zero off the height window). -/
noncomputable def lift (k : ℕ) {V : Type*} [Zero V] (u : MPt k → V) (p : Point) : V :=
  if h : p 3 ∈ Icc (0:ℝ) 4 then u (proj k p h) else 0

/-- Seam-aware `X_λ`: the periodic lift is differentiable on the slab, and the 268 clauses hold. -/
noncomputable def XlamS (k : ℕ) (lam : ℝ) : Set (MState k) :=
  {u | DifferentiableOn ℝ (lift k u) Slab ∧ u ∈ Xlam k lam}

/-- Seam-aware `H_μ` (γ general). -/
noncomputable def HmuGS (k : ℕ) (gamma mu : ℝ) : Set (MState k) :=
  {v | DifferentiableOn ℝ (lift k v) Slab ∧ v ∈ HmuG k gamma mu}

noncomputable def HmuS (k : ℕ) (mu : ℝ) : Set (MState k) := HmuGS k (1/3) mu

/-- Seam-aware `K = ker(L : X_λ → Y_λ)`. -/
noncomputable def KsetS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Set (MState k) :=
  {u | u ∈ XlamS k lam ∧ Lm u = 0}

/-- 248's MW hypothesis on the seam-aware carriers (same maps `D268`). -/
noncomputable def MWHypS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) : Prop :=
  KWMW248.MWHyp (D268 k Lm Gm) lam (XlamS k lam) (KsetS k Lm lam) (HmuS k)

theorem XlamS_sub (k : ℕ) (lam : ℝ) : XlamS k lam ⊆ Xlam k lam := fun _ h => h.2
theorem HmuS_sub (k : ℕ) (mu : ℝ) : HmuS k mu ⊆ Hmu k mu := fun _ h => h.2
theorem KsetS_sub (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : KsetS k Lm lam ⊆ Kset k Lm lam :=
  fun _ h => ⟨h.1.2, h.2⟩

/-! ## C1: the reviewer's seam field `KWMW268Seam.u` is excluded. -/

/-- Points on the chart line through the seam face `x₀ = 3`, height `11/30`. -/
noncomputable def pP (ε : ℝ) : Point := fun i => if i = 0 then 3 - ε else if i = 3 then 11/30 else 0
noncomputable def pM (ε : ℝ) : Point := fun i => if i = 0 then 3 + ε else if i = 3 then 11/30 else 0

theorem pP_y (ε : ℝ) : pP ε 3 ∈ Icc (0:ℝ) 4 := by simp [pP]; norm_num
theorem pM_y (ε : ℝ) : pM ε 3 ∈ Icc (0:ℝ) 4 := by simp [pM]; norm_num

theorem proj_pP (ε : ℝ) : proj 0 (pP ε) (pP_y ε) = mPlus ε := by
  refine Prod.ext (funext fun j => ?_) (Subtype.ext ?_)
  · fin_cases j <;> simp [proj, pP, mPlus]
  · simp [proj, pP, mPlus]

theorem proj_pM (ε : ℝ) : proj 0 (pM ε) (pM_y ε) = mMinus ε := by
  refine Prod.ext (funext fun j => ?_) (Subtype.ext ?_)
  · fin_cases j
    · have e : pM ε (Fin.castSucc (0 : Fin 3)) = 3 + ε := by simp [pM]
      show ((pM ε (Fin.castSucc (0 : Fin 3)) : ℝ) : AddCircle (2 * a 0)) =
        (((if ((0 : Fin 3) : ℕ) = 0 then -3 + ε else 0 : ℝ)) : AddCircle (2 * a 0))
      rw [e, if_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl), show (3 + ε : ℝ) = (-3 + ε) + 2 * a 0 by rw [a0]; ring, AddCircle.coe_add_period]
    all_goals simp [proj, pM, mMinus]
  · simp [proj, pM, mMinus]

theorem lift_pP (ε : ℝ) : lift 0 u (pP ε) = u (mPlus ε) := by
  rw [lift, dif_pos (pP_y ε), proj_pP]

theorem lift_pM (ε : ℝ) : lift 0 u (pM ε) = u (mMinus ε) := by
  rw [lift, dif_pos (pM_y ε), proj_pM]

theorem bs_c1 : bs c1 = 1 := bs.one_of_mem_closedBall (mem_closedBall_self (by norm_num [bs]))

/-- Value of the seam field just inside the face: the constant `G c1`. -/
theorem u_plus_val {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/80) : u (mPlus ε) = G c1 := by
  have hyp : ∀ q : Point, q 3 = 11/30 → q ∈ halfSpace := fun q hq => by show (0:ℝ) < q 3; rw [hq]; norm_num
  simp only [u, ext268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply]
  rw [chart_plus h0 h1]
  have hq := hyp (fun i => if i = 0 then 3 - ε else if i = 3 then 11/30 else 0) (by simp)
  rw [KWReal196.cutR_apply halfSpace _ _ _ hq, one_smul, KWReal196.cutR_apply halfSpace _ G _ hq, one_smul]
  have hb : bs (fun i => if i = 0 then 3 - ε else if i = 3 then 11/30 else 0) = 1 := by
    apply bs.one_of_mem_closedBall
    rw [mem_closedBall, dist_pi_le_iff (by norm_num [bs])]
    intro i; rw [Real.dist_eq]; fin_cases i <;> simp [c1, bs, abs_of_pos h0] <;> linarith
  simp only [KWMW268Seam.G, hb, bs_c1]
  rfl

theorem Gc1_ne : G c1 ≠ 0 := by
  have h := (u_jumps (ε := 1/160) (by norm_num) (by norm_num)).1
  rwa [u_plus_val (by norm_num) (by norm_num)] at h

/-- The periodic lift of the seam field is not differentiable on the slab (it jumps at `x₀ = 3`). -/
theorem u_lift_not_diff : ¬ DifferentiableOn ℝ (lift 0 u) Slab := by
  intro hd
  have hp : pP 0 ∈ Slab := ⟨by simp [pP], by simp [pP]; norm_num⟩
  have hc : ContinuousAt (lift 0 u) (pP 0) :=
    ((hd _ hp).differentiableAt (Slab_open.mem_nhds hp)).continuousAt
  have hn : 0 < ‖G c1‖ := norm_pos_iff.mpr Gc1_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (‖G c1‖ / 2) (half_pos hn)
  set ε : ℝ := min (δ / 2) (1/160) with hε
  have e0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have e1 : ε < 1/80 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have e2 : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have d1 : dist (pP ε) (pP 0) < δ := by
    rw [dist_pi_lt_iff hδ]; intro i
    fin_cases i <;> simp [pP, Real.dist_eq, abs_of_pos e0] <;> linarith
  have d2 : dist (pM ε) (pP 0) < δ := by
    rw [dist_pi_lt_iff hδ]; intro i
    fin_cases i <;> simp [pM, pP, Real.dist_eq, abs_of_pos e0] <;> linarith
  have v1 := hball d1
  have v2 := hball d2
  rw [lift_pP, u_plus_val e0 e1] at v1
  rw [lift_pM, (u_jumps e0 e1).2] at v2
  have t := dist_triangle (G c1) (lift 0 u (pP 0)) 0
  rw [dist_zero_right, dist_comm] at t
  rw [dist_comm] at v1 v2
  linarith

/-- C1 (compiled): the seam field is NOT in the seam-aware `X_λ`, for every `λ`. -/
theorem u_not_XlamS (lam : ℝ) : u ∉ XlamS 0 lam := fun h => u_lift_not_diff h.1

theorem u_not_KsetS (Lm : MState 0 →ₗ[ℝ] MSource 0) (lam : ℝ) : u ∉ KsetS 0 Lm lam :=
  fun h => u_not_XlamS lam h.1

theorem u_not_HmuS (mu : ℝ) : u ∉ HmuS 0 mu := fun h => u_lift_not_diff h.1

/-- Seam-clause-drop mutant (compiled): without the new clause the seam field is admitted
(reviewer's `KWMW268Seam.u_in_Xlam`). -/
theorem mut_drop_seam (lam : ℝ) : u ∈ Xlam 0 lam := KWMW268Seam.u_in_Xlam lam

/-! ## C2: a nonzero element of the seam-aware `H_μ` (a height profile, constant along the torus). -/

noncomputable def s0 : KWA1BackgroundInteraction.State := Classical.choose (exists_ne (0 : KWA1BackgroundInteraction.State))
theorem s0_ne : s0 ≠ 0 := Classical.choose_spec (exists_ne (0 : KWA1BackgroundInteraction.State))

/-- Height bump centred at `y = 1`. -/
noncomputable def b1 : ContDiffBump (1 : ℝ) := ⟨1/20, 1/10, by norm_num, by norm_num⟩

noncomputable def hy (y : ℝ) : KWA1BackgroundInteraction.State := b1 y • s0

theorem hy_cd : ContDiff ℝ 2 hy := b1.contDiff.smul contDiff_const

theorem hy_cs : HasCompactSupport hy := b1.hasCompactSupport.smul_right

/-- The witness `v(x, y) = r(y)^μ · b1(y) · s0` on `M` (tangentially constant). -/
noncomputable def vH (k : ℕ) (mu : ℝ) : MState k := fun m => rS (m.2 : ℝ) ^ mu • hy (m.2 : ℝ)

theorem rS_le4 {y : ℝ} (h0 : 0 ≤ y) (h4 : y ≤ 4) : rS y ≤ 4 := by
  have s0' := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ 1 - Real.smoothTransition (y - 2)),
    mul_le_mul_of_nonneg_left (by linarith : 4 - y ≤ 4) s0']

/-- One-variable profiles give `C0Bound` on the chart cube (γ = 1/3). -/
theorem c0_of_profile (k : ℕ) (phi : ℝ → KWA1BackgroundInteraction.State) (hc : HasCompactSupport phi)
    (hd : ContDiff ℝ 1 phi) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C → ∀ F : Point → KWA1BackgroundInteraction.State,
      (∀ p ∈ Q0box k, F p = phi (p 3)) → C0Bound k (1/3) C F := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd le_rfl
  refine ⟨|B| + 4 * L, by positivity, fun C hC F hF => ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩⟩
  · rw [hF p hp]; have := hB (p 3); have := le_abs_self B; have : (0:ℝ) ≤ L := L.2; linarith
  · rw [hF p hp, hF q hq, ← dist_eq_norm]
    have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
    have hr4 : rS (p 3) ≤ 4 := rS_le4 hp.2.1.le hp.2.2.le
    set x := dist p q / rS (p 3) with hx
    have x0 : 0 ≤ x := div_nonneg dist_nonneg hr.le
    have x1 : x ≤ 1 := by rw [hx, div_le_one hr]; linarith
    have hxr : x ≤ x ^ (1/3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' x0 x1 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hdist : dist p q = rS (p 3) * x := by rw [hx]; field_simp
    have h1 : dist (phi (p 3)) (phi (q 3)) ≤ L * dist p q :=
      (hL.dist_le_mul (p 3) (q 3)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist p q 3) L.2)
    have hL0 : (0:ℝ) ≤ L := L.2
    have hxp : 0 ≤ x ^ (1/3 : ℝ) := Real.rpow_nonneg x0 _
    have h2 : (L : ℝ) * dist p q ≤ 4 * L * x ^ (1/3 : ℝ) := by
      rw [hdist]; nlinarith [mul_le_mul_of_nonneg_left hr4 (mul_nonneg hL0 x0)]
    have h3 : 4 * (L : ℝ) * x ^ (1/3 : ℝ) ≤ C * x ^ (1/3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by have := abs_nonneg B; linarith) hxp
    linarith

theorem T_vH (k : ℕ) (mu : ℝ) {p : Point} (hp : p ∈ Q0box k) :
    (rS (p 3)) ^ (-mu) • T268 k (vH k mu) p = hy (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]
  show rS (p 3) ^ (-mu) • (rS (p 3) ^ mu • hy (p 3)) = hy (p 3)
  have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
  rw [smul_smul, Real.rpow_neg hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr mu).ne', one_smul]

theorem hy_hasFDeriv (p : Point) :
    HasFDerivAt (fun q : Point => hy (q 3)) ((fderiv ℝ hy (p 3)).comp (ContinuousLinearMap.proj 3)) p := by
  have h1 : HasFDerivAt hy (fderiv ℝ hy (p 3)) (p 3) := ((hy_cd.differentiable (by norm_num)) (p 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point => q 3) (ContinuousLinearMap.proj 3 : Point →L[ℝ] ℝ) p := hasFDerivAt_apply 3 p
  exact h1.comp p h2

/-- Scaled derivative profile along axis `i`. -/
noncomputable def kprof (i : Fin 4) (y : ℝ) : KWA1BackgroundInteraction.State :=
  rS y • fderiv ℝ hy y ((Pi.single i (1:ℝ) : Point) 3)

theorem kprof_cd (i : Fin 4) : ContDiff ℝ 1 (kprof i) :=
  rS_contDiff.smul ((hy_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

theorem kprof_cs (i : Fin 4) : HasCompactSupport (kprof i) := by
  apply HasCompactSupport.mono (hy_cs.fderiv (𝕜 := ℝ))
  intro y hy0 h0
  exact hy0 (by simp only [kprof]; rw [h0]; simp)

/-- C2 (compiled): `vH k μ` lies in the seam-aware `H_μ`. -/
theorem vH_in_HmuS (k : ℕ) (mu : ℝ) : vH k mu ∈ HmuS k mu := by
  have hF : ∀ p ∈ Q0box k, (fun p : Point => (rS (p 3)) ^ (-mu) • T268 k (vH k mu) p) p = hy (p 3) :=
    fun p hp => T_vH k mu hp
  have hev : ∀ p ∈ Q0box k, (fun p : Point => (rS (p 3)) ^ (-mu) • T268 k (vH k mu) p) =ᶠ[𝓝 p]
      (fun q : Point => hy (q 3)) :=
    fun p hp => Filter.eventually_of_mem ((Q0box_open k).mem_nhds hp) fun q hq => hF q hq
  refine ⟨?_, ?_⟩
  · -- seam clause: on the slab the lift is `y ↦ r(y)^μ hy(y)`
    intro p hp
    have hrp : 0 < rS (p 3) := rS_pos hp.1 hp.2
    have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
    have hb : DifferentiableAt ℝ rS (p 3) := (rS_contDiff (n := 1)).differentiable le_rfl (p 3)
    have hr1 : DifferentiableAt ℝ (fun q : Point => rS (q 3)) p := DifferentiableAt.comp (g := rS) (f := fun q : Point => q 3) p hb ha
    have hr2 : DifferentiableAt ℝ (fun q : Point => rS (q 3) ^ mu) p := hr1.rpow_const (Or.inl hrp.ne')
    have hh : DifferentiableAt ℝ (fun q : Point => hy (q 3)) p :=
      DifferentiableAt.comp (g := hy) (f := fun q : Point => q 3) p ((hy_cd.differentiable (by norm_num)) (p 3)) ha
    have hdiff : DifferentiableAt ℝ (fun q : Point => rS (q 3) ^ mu • hy (q 3)) p := hr2.smul hh
    refine hdiff.differentiableWithinAt.congr (fun q hq => ?_) ?_
    · simp only [lift, dif_pos (show q 3 ∈ Icc (0:ℝ) 4 from ⟨hq.1.le, hq.2.le⟩)]; rfl
    · simp only [lift, dif_pos (show p 3 ∈ Icc (0:ℝ) 4 from ⟨hp.1.le, hp.2.le⟩)]; rfl
  · simp only [HmuG, Set.mem_setOf_eq]
    refine ⟨fun p hp => ?_, ?_⟩
    · have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
      have hh : DifferentiableAt ℝ (fun q : Point => hy (q 3)) p :=
        DifferentiableAt.comp (g := hy) (f := fun q : Point => q 3) p ((hy_cd.differentiable (by norm_num)) (p 3)) ha
      exact hh.differentiableWithinAt.congr (fun q hq => hF q hq) (hF p hp)
    obtain ⟨C0, hC0, hC0b⟩ := c0_of_profile k hy hy_cs (hy_cd.of_le (by norm_num))
    choose Ci hCi0 hCib using fun i : Fin 4 => c0_of_profile k (kprof i) (kprof_cs i) (kprof_cd i)
    have hsum : ∀ i, Ci i ≤ ∑ j, Ci j := fun i =>
      Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
    have hS : 0 ≤ ∑ j, Ci j := Finset.sum_nonneg fun j _ => hCi0 j
    refine ⟨C0 + ∑ j, Ci j, by linarith, hC0b _ (by linarith) _ hF, fun i => hCib i _ (by linarith [hsum i]) _ ?_⟩
    intro p hp
    rw [(hev p hp).fderiv_eq, (hy_hasFDeriv p).fderiv]
    rfl

theorem vH_ne_zero (k : ℕ) (mu : ℝ) : vH k mu ≠ 0 := by
  intro h
  have e := congrFun h ((fun _ => 0), ⟨1, by norm_num, by norm_num⟩)
  have hb : b1 1 = 1 := b1.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b1]))
  simp only [vH, hy, hb, one_smul, rS_lo (by norm_num : (1:ℝ) ≤ 2), Real.one_rpow, Pi.zero_apply] at e
  exact s0_ne e

/-- C2 headline: the seam-aware `H_μ` has a nonzero element for every `k`, `μ`. -/
theorem HmuS_nonzero (k : ℕ) (mu : ℝ) : ∃ v ∈ HmuS k mu, v ≠ 0 := ⟨vH k mu, vH_in_HmuS k mu, vH_ne_zero k mu⟩

/-- Profile-drop mutant (compiled): with the profile value `s0` replaced by `0` the witness is `0`,
so `vH_ne_zero` rests on `s0_ne`. -/
theorem mut_zero_profile (k : ℕ) (mu : ℝ) :
    (fun m : MPt k => rS (m.2 : ℝ) ^ mu • (b1 (m.2 : ℝ) • (0 : KWA1BackgroundInteraction.State))) = 0 := by
  funext m; simp

end KWMW272
