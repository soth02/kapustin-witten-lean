import Main328
import Review272
/-! Job 366: the accepted G2 inclusion `KWG2328.HmuS_sub_HmuS2` exercised on the tangentially varying
272-review field `wT k = sin(pi x0 / a k) * hy(y)` (C2 non-vacuity). Explicit weight `mu = 0`, every `k`. -/
noncomputable section
open Set Filter Metric
open scoped Topology Classical

namespace KWG2366
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW272R KWHoelder283S KWG1305S KWG2318 KWG2328

/-- Bounded and globally Lipschitz (sup metric on `Point`). -/
def BL (f1 : Point → KWA1BackgroundInteraction.State) : Prop :=
  ∃ B L : ℝ, 0 ≤ L ∧ (∀ p, ‖f1 p‖ ≤ B) ∧ ∀ p q, ‖f1 p - f1 q‖ ≤ L * dist p q

theorem BL_add {f1 f2 : Point → KWA1BackgroundInteraction.State} (h1 : BL f1) (h2 : BL f2) :
    BL (fun p => f1 p + f2 p) := by
  obtain ⟨B1, L1, hL1, hb1, hl1⟩ := h1
  obtain ⟨B2, L2, hL2, hb2, hl2⟩ := h2
  refine ⟨B1 + B2, L1 + L2, by linarith, fun p => (norm_add_le _ _).trans (add_le_add (hb1 p) (hb2 p)),
    fun p q => ?_⟩
  rw [add_sub_add_comm]
  calc _ ≤ ‖f1 p - f1 q‖ + ‖f2 p - f2 q‖ := norm_add_le _ _
    _ ≤ L1 * dist p q + L2 * dist p q := add_le_add (hl1 p q) (hl2 p q)
    _ = (L1 + L2) * dist p q := by ring

theorem trig_abs (A c d x : ℝ) : |A * Real.sin (c * x + d)| ≤ |A| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem sin_lip1 : LipschitzWith 1 Real.sin :=
  lipschitzWith_of_nnnorm_deriv_le Real.differentiable_sin fun x => by
    rw [Real.deriv_sin, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    exact Real.abs_cos_le_one x

theorem trig_lip (A c d x y : ℝ) :
    |A * Real.sin (c * x + d) - A * Real.sin (c * y + d)| ≤ |A| * |c| * |x - y| := by
  have h := sin_lip1.dist_le_mul (c * x + d) (c * y + d)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show c * x + d - (c * y + d) = c * (x - y) by ring, abs_mul] at h
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg A)

/-- Product of a tangential sine profile and a compactly supported `C^1` height profile. -/
theorem BL_prod_trig (A c d : ℝ) (psi : ℝ → KWA1BackgroundInteraction.State) (hc : HasCompactSupport psi)
    (hd : ContDiff ℝ 1 psi) : BL (fun p => (A * Real.sin (c * p 0 + d)) • psi (p 3)) := by
  obtain ⟨Bp, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨Lp, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd le_rfl
  have hB0 : 0 ≤ Bp := (norm_nonneg _).trans (hB 0)
  have hL0 : (0:ℝ) ≤ Lp := Lp.2
  have hA0 : 0 ≤ |A| := abs_nonneg A
  have hc0 : 0 ≤ |c| := abs_nonneg c
  refine ⟨|A| * Bp, |A| * |c| * Bp + |A| * Lp, by positivity, fun p => ?_, fun p q => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (trig_abs _ _ _ _) (hB _) (norm_nonneg _) hA0
  · have e : (A * Real.sin (c * p 0 + d)) • psi (p 3) - (A * Real.sin (c * q 0 + d)) • psi (q 3) =
        (A * Real.sin (c * p 0 + d) - A * Real.sin (c * q 0 + d)) • psi (p 3) +
          (A * Real.sin (c * q 0 + d)) • (psi (p 3) - psi (q 3)) := by
      rw [sub_smul, smul_sub]; abel
    have d0 : |p 0 - q 0| ≤ dist p q := by rw [← Real.dist_eq]; exact dist_le_pi_dist p q 0
    have d3 : ‖psi (p 3) - psi (q 3)‖ ≤ Lp * dist p q := by
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul (p 3) (q 3)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist p q 3) hL0)
    have t1 : ‖(A * Real.sin (c * p 0 + d) - A * Real.sin (c * q 0 + d)) • psi (p 3)‖ ≤
        |A| * |c| * Bp * dist p q := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ (|A| * |c| * dist p q) * Bp :=
            mul_le_mul ((trig_lip _ _ _ _ _).trans (mul_le_mul_of_nonneg_left d0 (by positivity)))
              (hB _) (norm_nonneg _) (by positivity)
        _ = |A| * |c| * Bp * dist p q := by ring
    have t2 : ‖(A * Real.sin (c * q 0 + d)) • (psi (p 3) - psi (q 3))‖ ≤ |A| * Lp * dist p q := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ |A| * (Lp * dist p q) := mul_le_mul (trig_abs _ _ _ _) d3 (norm_nonneg _) hA0
        _ = |A| * Lp * dist p q := by ring
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ |A| * |c| * Bp * dist p q + |A| * Lp * dist p q := add_le_add t1 t2
      _ = (|A| * |c| * Bp + |A| * Lp) * dist p q := by ring

/-- `BL` fields give `C0Bound` on the chart cube (γ = 1/3); same constants as accepted `c0_of_profile`. -/
theorem c0_of_BL (k : ℕ) {f1 : Point → KWA1BackgroundInteraction.State} (h : BL f1) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C → ∀ F : Point → KWA1BackgroundInteraction.State,
      (∀ p ∈ Q0box k, F p = f1 p) → C0Bound k (1/3) C F := by
  obtain ⟨B, L, hL0, hB, hL⟩ := h
  refine ⟨|B| + 4 * L, by positivity, fun C hC F hF => ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩⟩
  · rw [hF p hp]; have := hB p; have := le_abs_self B; linarith
  · rw [hF p hp, hF q hq]
    have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
    have hr4 : rS (p 3) ≤ 4 := rS_le4 hp.2.1.le hp.2.2.le
    set x := dist p q / rS (p 3) with hx
    have x0 : 0 ≤ x := div_nonneg dist_nonneg hr.le
    have x1 : x ≤ 1 := by rw [hx, div_le_one hr]; linarith
    have hxr : x ≤ x ^ (1/3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' x0 x1 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hdist : dist p q = rS (p 3) * x := by rw [hx]; field_simp
    have h1 := hL p q
    have hxp : 0 ≤ x ^ (1/3 : ℝ) := Real.rpow_nonneg x0 _
    have h2 : L * dist p q ≤ 4 * L * x ^ (1/3 : ℝ) := by
      rw [hdist]; nlinarith [mul_le_mul_of_nonneg_left hr4 (mul_nonneg hL0 x0)]
    have h3 : 4 * L * x ^ (1/3 : ℝ) ≤ C * x ^ (1/3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by have := abs_nonneg B; linarith) hxp
    linarith

/-! ## The field `wT k` on the chart cube. -/

/-- Derivative of the accepted tangential profile `g k x = sin(pi x / a k)`. -/
noncomputable def gd (k : ℕ) (x : ℝ) : ℝ := Real.cos (Real.pi * x / a k) * (Real.pi / a k)

theorem g_hasDeriv (k : ℕ) (x : ℝ) : HasDerivAt (g k) (gd k x) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.pi * x / a k) (Real.pi / a k) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const (a k)
  exact (Real.hasDerivAt_sin _).comp x h1

theorem Phi0_hasFDeriv (k : ℕ) (p : Point) :
    HasFDerivAt (fun q : Point => g k (q 0) • hy (q 3))
      (g k (p 0) • ((fderiv ℝ hy (p 3)).comp (ContinuousLinearMap.proj 3 : Point →L[ℝ] ℝ)) +
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gd k (p 0))).comp
          (ContinuousLinearMap.proj 0 : Point →L[ℝ] ℝ)).smulRight (hy (p 3)))) p := by
  have hc : HasFDerivAt (fun q : Point => g k (q 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gd k (p 0))).comp
        (ContinuousLinearMap.proj 0 : Point →L[ℝ] ℝ)) p :=
    HasFDerivAt.comp (g := g k) (f := fun q : Point => q 0) p (g_hasDeriv k (p 0)).hasFDerivAt
      (hasFDerivAt_apply 0 p)
  exact hc.smul (hy_hasFDeriv p)

/-- On the chart cube, `r^(-0) • T wT = g(x0) • hy(y)`. -/
theorem T_wT (k : ℕ) {p : Point} (hp : p ∈ Q0box k) :
    (rS (p 3)) ^ (-(0:ℝ)) • T268 k (wT k) p = g k (p 0) • hy (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, neg_zero, Real.rpow_zero, one_smul]
  rfl

theorem g_trig (k : ℕ) (x : ℝ) : g k x = 1 * Real.sin (Real.pi / a k * x + 0) := by
  simp only [g, one_mul, add_zero]; congr 1; ring

theorem gd_trig (k : ℕ) (x : ℝ) :
    gd k x = (Real.pi / a k) * Real.sin (Real.pi / a k * x + Real.pi / 2) := by
  simp only [gd, Real.sin_add_pi_div_two]; rw [mul_comm]; congr 2; ring

/-- Value profile. -/
noncomputable def Phi (k : ℕ) (p : Point) : KWA1BackgroundInteraction.State :=
  (1 * Real.sin (Real.pi / a k * p 0 + 0)) • hy (p 3)

/-- Scaled derivative profile along axis `i`. -/
noncomputable def Psi (k : ℕ) (i : Fin 4) (p : Point) : KWA1BackgroundInteraction.State :=
  (1 * Real.sin (Real.pi / a k * p 0 + 0)) • kprof i (p 3) +
    (((Pi.single i (1:ℝ) : Point) 0 * (Real.pi / a k)) * Real.sin (Real.pi / a k * p 0 + Real.pi / 2)) •
      (rS (p 3) • hy (p 3))

theorem Phi_BL (k : ℕ) : BL (Phi k) := BL_prod_trig 1 _ 0 hy hy_cs (hy_cd.of_le (by norm_num))

theorem rhy_cs : HasCompactSupport (rS • hy) := HasCompactSupport.smul_left (f := rS) hy_cs

theorem rhy_cd : ContDiff ℝ 1 (rS • hy) := rS_contDiff.smul (hy_cd.of_le (by norm_num))

theorem Psi_BL (k : ℕ) (i : Fin 4) : BL (Psi k i) :=
  BL_add (BL_prod_trig 1 _ 0 (kprof i) (kprof_cs i) (kprof_cd i))
    (BL_prod_trig _ _ _ (rS • hy) rhy_cs rhy_cd)

theorem deriv_val (k : ℕ) (i : Fin 4) {p : Point} (hp : p ∈ Q0box k) :
    rS (p 3) • fderiv ℝ (fun p : Point => (rS (p 3)) ^ (-(0:ℝ)) • T268 k (wT k) p) p (Pi.single i 1) =
      Psi k i p := by
  have hev : (fun p : Point => (rS (p 3)) ^ (-(0:ℝ)) • T268 k (wT k) p) =ᶠ[𝓝 p]
      (fun q : Point => g k (q 0) • hy (q 3)) :=
    Filter.eventually_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) fun q hq => T_wT k hq
  rw [hev.fderiv_eq, (Phi0_hasFDeriv k p).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
    smul_eq_mul, Psi, kprof]
  rw [← g_trig, mul_assoc, ← gd_trig, smul_add, smul_comm (rS (p 3)) (g k (p 0)),
    smul_comm (rS (p 3)) ((Pi.single i (1:ℝ) : Point) 0 * gd k (p 0))]

/-- Card (b): `wT k ∈ HmuS k 0` for every `k`. -/
theorem wT_in_HmuS (k : ℕ) : wT k ∈ HmuS k 0 := by
  have hF : ∀ p ∈ Q0box k, (fun p : Point => (rS (p 3)) ^ (-(0:ℝ)) • T268 k (wT k) p) p = Phi k p :=
    fun p hp => (T_wT k hp).trans (by simp only [Phi, ← g_trig])
  refine ⟨wT_seam k, ?_⟩
  simp only [HmuG, Set.mem_setOf_eq]
  refine ⟨fun p hp => ?_, ?_⟩
  · exact (Phi0_hasFDeriv k p).differentiableAt.differentiableWithinAt.congr (fun q hq => T_wT k hq) (T_wT k hp)
  obtain ⟨C0, hC0, hC0b⟩ := c0_of_BL k (Phi_BL k)
  choose Ci hCi0 hCib using fun i : Fin 4 => c0_of_BL k (Psi_BL k i)
  have hsum : ∀ i, Ci i ≤ ∑ j, Ci j := fun i =>
    Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
  have hS : 0 ≤ ∑ j, Ci j := Finset.sum_nonneg fun j _ => hCi0 j
  refine ⟨C0 + ∑ j, Ci j, by linarith, hC0b _ (by linarith) _ hF,
    fun i => hCib i _ (by linarith [hsum i]) _ fun p hp => deriv_val k i hp⟩

/-- Card (c): the accepted inclusion carries `wT k` into `HmuS2 k 0`. -/
theorem wT_in_HmuS2 (k : ℕ) : wT k ∈ HmuS2 k 0 := HmuS_sub_HmuS2 k 0 (wT_in_HmuS k)

/-- Card (c) headline: `HmuS2 k 0` contains a tangentially NON-constant element, reached through the
literal accepted consumer `KWG2328.HmuS_sub_HmuS2`. -/
theorem HmuS2_nonconst (k : ℕ) : ∃ v ∈ HmuS2 k 0, lift k v (q1 k) ≠ lift k v q0 :=
  ⟨wT k, wT_in_HmuS2 k, wT_varies k⟩

end KWG2366
