import Holder532
set_option autoImplicit false
noncomputable section
namespace KWE2RhsTwo
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWE2505
open scoped ContDiff Topology

abbrev Hessian := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Point) ℝ

noncomputable def multiplier (u : Point → ℝ) (p : Point) : ℝ :=
  2 * coefficient p * Real.exp (-2*u p)

noncomputable def remainder (u : Point → ℝ) (p : Point) : Hessian :=
  iteratedFDeriv ℝ 2 (rhs u) p - multiplier u p • iteratedFDeriv ℝ 2 u p

noncomputable def D2Rhs : Prop :=
  ∀ u : Point → ℝ,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace →
    LocalCH 2 u → ContDiffOn ℝ 1 (remainder u) scalarHalfSpace

theorem decomposition (u : Point → ℝ) (p : Point) :
    iteratedFDeriv ℝ 2 (rhs u) p =
      remainder u p + multiplier u p • iteratedFDeriv ℝ 2 u p := by
  simp only [remainder, sub_add_cancel]

theorem c1_holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : ContDiffOn ℝ 1 f scalarHalfSpace)
    (a : Point) {r : ℝ} (hr : 0 < r) (hH : eClosedBall a r ⊆ scalarHalfSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ eClosedBall a r, ∀ q ∈ eClosedBall a r,
      ‖f p-f q‖ ≤ C * (Real.sqrt (sqDist p q))^(1/4:ℝ) := by
  have hc := (hf.continuousOn_fderiv_of_isOpen isOpen_scalarHalfSpace (by norm_num)).mono hH
  obtain ⟨C,hC⟩ := (ball_compact a hr.le).exists_bound_of_continuousOn hc
  have hL : ∀ p ∈ eClosedBall a r, ∀ q ∈ eClosedBall a r,
      ‖f p-f q‖ ≤ max C 0 * ‖p-q‖ := by
    intro p hp q hq
    exact (ball_convex a r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hf.differentiableOn (by norm_num) x (hH hx)).differentiableAt (isOpen_scalarHalfSpace.mem_nhds (hH hx)))
      (fun x hx => (hC x hx).trans (le_max_left _ _)) hq hp
  refine ⟨max C 0 * max (6*r) 1, mul_nonneg (le_max_right _ _) (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_right _ _)), ?_⟩
  intro p hp q hq
  have hb := bounded_quarter (Real.sqrt_nonneg (sqDist p q)) (ball_edist_bound a hr.le hp hq)
  have h := (hL p hp q hq).trans (mul_le_mul_of_nonneg_left ((norm_sub_le_edist p q).trans hb) (le_max_right C 0))
  simpa only [mul_assoc] using h

theorem multiplier_c1 {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : LocalCH 2 u) : ContDiffOn ℝ 1 (multiplier u) scalarHalfSpace := by
  exact (contDiffOn_const.mul (hQ.of_le (by exact_mod_cast le_top (a := (1:ℕ∞))))).mul
    ((contDiffOn_const.mul ((localCH_contDiffOn hu).of_le (by norm_num))).exp)

theorem rhs_localCH2_of_remainder_c1 {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : LocalCH 2 u) (hD : ContDiffOn ℝ 1 (remainder u) scalarHalfSpace) :
    LocalCH 2 (rhs u) := by
  intro a r hr hH
  have hru := rhs_C2 hQ (localCH_contDiffOn hu)
  have hlo : LocalCH 1 (rhs u) := contDiff_succ_localCH hru
  refine ⟨hru.mono hH, ?_⟩
  intro j hj
  by_cases hj1 : j ≤ 1
  · exact (hlo a r hr hH).2 j hj1
  have hj2 : j = 2 := by omega
  subst j
  obtain ⟨A,hA,hAc⟩ := c1_holder hD a hr hH
  have hmc := multiplier_c1 hQ hu
  obtain ⟨C,hC,hCc⟩ := c1_holder hmc a hr hH
  obtain ⟨D,hD0,hDc⟩ := (hu a r hr hH).2 2 (by omega)
  obtain ⟨F,hF⟩ := (ball_compact a hr.le).exists_bound_of_continuousOn (hmc.continuousOn.mono hH)
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 u) scalarHalfSpace := by
    intro p hp
    exact (((localCH_contDiffOn hu).contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)).iteratedFDeriv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨G,hG⟩ := (ball_compact a hr.le).exists_bound_of_continuousOn (hcont.mono hH)
  have hprod := holder_smul (le_max_right F 0) (le_max_right G 0) hC hD0
    (fun p hp => (hF p hp).trans (le_max_left F 0))
    (fun p hp => (hG p hp).trans (le_max_left G 0)) hCc hDc
  refine ⟨A + (max F 0 * D + C * max G 0), by positivity, ?_⟩
  intro p hp q hq
  rw [decomposition u p, decomposition u q]
  calc
    _ = ‖(remainder u p-remainder u q) +
      (multiplier u p • iteratedFDeriv ℝ 2 u p-multiplier u q • iteratedFDeriv ℝ 2 u q)‖ := by congr 1; abel
    _ ≤ ‖remainder u p-remainder u q‖ +
      ‖multiplier u p • iteratedFDeriv ℝ 2 u p-multiplier u q • iteratedFDeriv ℝ 2 u q‖ := norm_add_le _ _
    _ ≤ A * (Real.sqrt (sqDist p q))^(1/4:ℝ) +
      (max F 0 * D + C * max G 0) * (Real.sqrt (sqDist p q))^(1/4:ℝ) := add_le_add (hAc p hp q hq) (hprod p hp q hq)
    _ = _ := by ring

theorem rhsTwo_of_D2Rhs (hD : D2Rhs) : RhsTwo505 := by
  intro u hQ hu
  exact rhs_localCH2_of_remainder_c1 hQ hu (hD u hQ hu)

theorem e2Lean_of_E2cd_of_D2Rhs (hc : E2c491) (hd : E2d491) (hD : D2Rhs) : E2Lean :=
  KWE2505.e2Lean_of_E2cd_r2 hc hd (rhsTwo_of_D2Rhs hD)

theorem scalarData_of_E1cd_of_D2Rhs (h1 : E1Lean) (hc : E2c491) (hd : E2d491) (hD : D2Rhs) :
    ∃ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d ∧ ScalarData d :=
  KWE2505.scalarData_of_E1cd_r2 h1 hc hd (rhsTwo_of_D2Rhs hD)
end KWE2RhsTwo
