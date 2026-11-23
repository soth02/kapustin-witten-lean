import Bound388
/-! Job 388 (MW-CODOMAIN510-Lean), part 2: MW (5.10) for the concrete `L = LSx k` (368) on the seam-aware
`XlamS` (272) into `YlamS` (369), with the squared weighted bound `∫ Y-density ≤ 512 · ∫ X-density`. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace KWC388
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWL368 KWYlam369
open KWStaticKWReconstruction

theorem lift_eq_T268 (k : ℕ) (u : MState k) {q : Point} (hq : q ∈ Q0box k) :
    lift k u q = T268 k u q := by
  simp only [lift, T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos (Q0box_y hq), dif_pos hq]

theorem lift_eventuallyEq (k : ℕ) (u : MState k) {p : Point} (hp : p ∈ Q0box k) :
    lift k u =ᶠ[𝓝 p] T268 k u :=
  Filter.eventuallyEq_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) fun _ hq => lift_eq_T268 k u hq

theorem Q0box_slab {k : ℕ} {p : Point} (hp : p ∈ Q0box k) : p ∈ Slab := ⟨hp.2.1, hp.2.2⟩

/-- On the chart cube the realized `LSx k u` is the 321 operator applied to the lift. -/
theorem TS_LSx (k : ℕ) {u : MState k} (hu : u ∈ DomS k) {p : Point} (hp : p ∈ Q0box k) :
    TS k (LSx k u) p = Pstd (corrOf (lift k u)) p := by
  simp only [TS, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]
  rw [LSx_eq k hu, KWMW268N.chart_proj k hp]
  unfold physS
  rw [if_pos (Q0box_slab hp)]

theorem deriv1_le (f : StateField) (p : Point) (hf : DifferentiableAt ℝ f p) :
    ‖derivatives (corrOf f).1 p‖ ≤ ∑ i : Fin 4, ‖fderiv ℝ f p (Pi.single i 1)‖ := by
  have hd : HasFDerivAt (corrOf f).1 ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ f p)) p :=
    hf.hasFDerivAt.fst
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun axis => ?_
  rw [← KWA1PullbackJets.fderiv_coordinate _ p hd.differentiableAt axis, hd.fderiv]
  exact (norm_fst_le _).trans (Finset.single_le_sum (f := fun i : Fin 4 => ‖fderiv ℝ f p (Pi.single i 1)‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ axis))

theorem deriv2_le (f : StateField) (p : Point) (hf : DifferentiableAt ℝ f p) :
    ‖derivatives (corrOf f).2 p‖ ≤ ∑ i : Fin 4, ‖fderiv ℝ f p (Pi.single i 1)‖ := by
  have hd : HasFDerivAt (corrOf f).2 ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f p)) p :=
    hf.hasFDerivAt.snd
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun axis => ?_
  rw [← KWA1PullbackJets.fderiv_coordinate _ p hd.differentiableAt axis, hd.fderiv]
  exact (norm_snd_le _).trans (Finset.single_le_sum (f := fun i : Fin 4 => ‖fderiv ℝ f p (Pi.single i 1)‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ axis))

/-- Field-level pointwise bound: `‖L f‖ ≤ 8 Σ‖∂_i f‖ + 16 y⁻¹ ‖f‖`. -/
theorem Pstd_field_le (f : StateField) (p : Point) (hf : DifferentiableAt ℝ f p) (hy : 0 < p 3) :
    ‖Pstd (corrOf f) p‖ ≤ 8 * ∑ i : Fin 4, ‖fderiv ℝ f p (Pi.single i 1)‖ + 16 * (p 3)⁻¹ * ‖f p‖ := by
  have h := Pstd_le (corrOf f) p
  have h1 := deriv1_le f p hf
  have h2 := deriv2_le f p hf
  have e1 : ‖(corrOf f).1 p‖ ≤ ‖f p‖ := norm_fst_le (f p)
  have e2 : ‖(corrOf f).2 p‖ ≤ ‖f p‖ := norm_snd_le (f p)
  rw [abs_of_pos (inv_pos.2 hy)] at h
  have ht := (inv_pos.2 hy).le
  have := norm_nonneg ((corrOf f).1 p); have := norm_nonneg ((corrOf f).2 p)
  nlinarith

/-- The real-number inequality behind the density comparison (pure algebra, constant 512). -/
theorem real_key (L F r t w D0 D1 D2 D3 : ℝ) (hL0 : 0 ≤ L) (hr : 0 < r) (ht : 0 < t)
    (hrt : r * t ≤ 1) (hw : 0 ≤ w) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3)
    (hL : L ≤ 8 * (D0 + D1 + D2 + D3) + 16 * t * F) :
    w * r ^ 2 * L ^ 2 ≤ 512 * (w * (F ^ 2 + ((r * D0) ^ 2 + (r * D1) ^ 2 + (r * D2) ^ 2 + (r * D3) ^ 2))) := by
  have hsq : L ^ 2 ≤ (8 * (D0 + D1 + D2 + D3) + 16 * t * F) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hS : (D0 + D1 + D2 + D3) ^ 2 ≤ 4 * (D0 ^ 2 + D1 ^ 2 + D2 ^ 2 + D3 ^ 2) := by
    nlinarith [sq_nonneg (D0 - D1), sq_nonneg (D0 - D2), sq_nonneg (D0 - D3), sq_nonneg (D1 - D2),
      sq_nonneg (D1 - D3), sq_nonneg (D2 - D3)]
  have hab : (8 * (D0 + D1 + D2 + D3) + 16 * t * F) ^ 2 ≤
      128 * (D0 + D1 + D2 + D3) ^ 2 + 512 * (t * F) ^ 2 := by
    nlinarith [sq_nonneg (8 * (D0 + D1 + D2 + D3) - 16 * t * F)]
  have hrt2 : (r * t) ^ 2 ≤ 1 := by
    have : 0 ≤ r * t := mul_nonneg hr.le ht.le
    nlinarith
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have h1 : r ^ 2 * L ^ 2 ≤ r ^ 2 * (128 * (D0 + D1 + D2 + D3) ^ 2 + 512 * (t * F) ^ 2) :=
    mul_le_mul_of_nonneg_left (hsq.trans hab) hr2
  have h2 : r ^ 2 * (128 * (D0 + D1 + D2 + D3) ^ 2) ≤ r ^ 2 * (512 * (D0 ^ 2 + D1 ^ 2 + D2 ^ 2 + D3 ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hr2
  have h3 : (r * t) ^ 2 * F ^ 2 ≤ F ^ 2 := by nlinarith [sq_nonneg F]
  have h4 : r ^ 2 * L ^ 2 ≤ 512 * (F ^ 2 + ((r * D0) ^ 2 + (r * D1) ^ 2 + (r * D2) ^ 2 + (r * D3) ^ 2)) := by
    have e : r ^ 2 * (512 * (t * F) ^ 2) = 512 * ((r * t) ^ 2 * F ^ 2) := by ring
    nlinarith
  calc w * r ^ 2 * L ^ 2 = w * (r ^ 2 * L ^ 2) := by ring
    _ ≤ w * (512 * (F ^ 2 + ((r * D0) ^ 2 + (r * D1) ^ 2 + (r * D2) ^ 2 + (r * D3) ^ 2))) :=
        mul_le_mul_of_nonneg_left h4 hw
    _ = _ := by ring

/-- **Density comparison** on the chart cube, constant 512. -/
theorem density_le (k : ℕ) (lam : ℝ) {u : MState k} (hu : u ∈ DomS k) {p : Point} (hp : p ∈ Q0box k) :
    ylamDensity lam (TS k (LSx k u)) p ≤ 512 * weightedDensity lam (T268 k u) p := by
  have hslab := Q0box_slab hp
  have hy : 0 < p 3 := hp.2.1
  have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
  have hry : rS (p 3) ≤ p 3 := rS_le_self hy
  have hdiff : DifferentiableAt ℝ (lift k u) p :=
    (hu : DifferentiableOn ℝ (lift k u) Slab).differentiableAt (Slab_open.mem_nhds hslab)
  have hev := lift_eventuallyEq k u hp
  have hval : lift k u p = T268 k u p := hev.eq_of_nhds
  have hfd : fderiv ℝ (lift k u) p = fderiv ℝ (T268 k u) p := hev.fderiv_eq
  have hL := Pstd_field_le (lift k u) p hdiff hy
  rw [hfd, hval, ← TS_LSx k hu hp, Fin.sum_univ_four] at hL
  have ht : 0 < (p 3)⁻¹ := inv_pos.2 hy
  have hrt : rS (p 3) * (p 3)⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hry ht.le
    rwa [mul_inv_cancel₀ hy.ne'] at this
  have hw : 0 < rS (p 3) ^ (-2 * lam - 1) := Real.rpow_pos_of_pos hr _
  have hsplit : rS (p 3) ^ (1 - 2 * lam) = rS (p 3) ^ (-2 * lam - 1) * rS (p 3) ^ 2 := by
    rw [← Real.rpow_natCast (rS (p 3)) 2, ← Real.rpow_add hr]; congr 1; push_cast; ring
  have key := real_key _ _ _ _ _ _ _ _ _ (norm_nonneg _) hr ht hrt hw.le (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hL
  unfold ylamDensity weightedDensity scaledJet
  rw [Fin.sum_univ_four, norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hsplit]
  exact key

/-- **(b) NEW-L-BDD, squared lintegral form** (explicit constant `C² = 512`), on all of `DomS k`. -/
theorem ylam_lintegral_le (k : ℕ) (lam : ℝ) {u : MState k} (hu : u ∈ DomS k) :
    ∫⁻ p in Q0box k, ENNReal.ofReal (ylamDensity lam (TS k (LSx k u)) p) ≤
      ENNReal.ofReal 512 * ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k u) p) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_Q0box k)).2
    (Filter.Eventually.of_forall fun p hp => ?_))
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (density_le k lam hu hp)

/-- **(a) MW (5.10)**: the concrete `L = LSx k` maps the seam-aware `XlamS` into `YlamS`. -/
theorem codomain510_LSx (k : ℕ) (lam : ℝ) : Codomain510 k (LSx k) lam := by
  intro u hu
  show ∫⁻ p in Q0box k, ENNReal.ofReal (ylamDensity lam (TS k (LSx k u)) p) < ⊤
  exact (ylam_lintegral_le k lam (XlamS_le k lam hu)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2.2)

end KWC388
