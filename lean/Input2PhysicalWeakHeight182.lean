import Input2OrdinaryHeightCurrent182
import Input2OrdinaryCurrentLower182
import Input2OrdinaryPhysicalDensities181
import Input2OrdinaryFullRemainder143
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff ENNReal InnerProductSpace ComplexInnerProductSpace
namespace Input2PhysicalWeakHeight182
theorem physical_weak_height_inequality
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (K : Set X3) (hK : IsCompact K)
  (hB : ∀ x ∈ K,
    0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) :
  ∃ h : ℝ, 0 < h ∧
    ∀ u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain,
      (∀ᵐ x ∂muX, x ∉ K →
        ((u : Carrier muX) : X3 → CValue) x = 0) →
      let B : X3 → ℝ := fun x =>
        KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
      let c : X3 → ℝ := fun x =>
        KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
      let s : X3 → ℝ := fun x =>
        KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
      let Ri : X3 → CValue → CValue := fun x =>
        Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
      let u0 : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
      let g0 : X3 → CValue :=
        ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue)
      let w : X3 → CValue := fun x => Ri x (u0 x)
      let m : X3 → ℝ := fun x => ‖u0 x‖ ^ 2
      let q : X3 → ℝ := fun x =>
        (⟪Input2OrdinaryModelCurrent141.betaC (w x), w x⟫_ℂ).re
      let b : X3 → ℝ := fun x => 2 * ‖g0 x‖ * ‖u0 x‖
      let nu : Measure X3 := muX.restrict {x : X3 | x 2 < h}
      ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ Ioo 0 h → (∀ y : ℝ, 0 ≤ phi y) →
        Integrable (fun x : X3 => phi (x 2) * (m x / x 2)) nu ∧
          Integrable (fun x : X3 => deriv phi (x 2) * q x) nu ∧
          Integrable (fun x : X3 => phi (x 2) * b x) nu ∧
          ((3 : ℝ) / 2) *
              (∫ x : X3, phi (x 2) * (m x / x 2) ∂nu) ≤
            -(∫ x : X3, deriv phi (x 2) * q x ∂nu) +
              (∫ x : X3, phi (x 2) * b x ∂nu) := by
  let bproj : X3 → KWTargetApproximation.BoundaryPoint :=
    fun x => ![0, x 0, x 1]
  have hbproj_cont : Continuous bproj := by
    refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_apply (0 : Fin 3)
    · exact continuous_apply (1 : Fin 3)
  let Kb : Set KWTargetApproximation.BoundaryPoint := bproj '' K
  have hKb_cpt : IsCompact Kb := hK.image hbproj_cont
  have hKb_ord : Kb ⊆ KWTargetBoundary.ordinaryBoundary d := by
    rintro q ⟨x, hxK, rfl⟩
    exact hB x hxK
  obtain ⟨h, hh, hWN_bound⟩ :=
    (Input2OrdinaryFullRemainder143.ordinary_full_remainder d hs).2.2
      Kb hKb_cpt hKb_ord ((1 : ℝ) / 4) (by norm_num)
  refine ⟨h, hh, ?_⟩
  intro u hu B c s Ri u0 g0 w m q b nu phi hphi_smooth hphi_cs hphi_sub hphi_nonneg
  obtain ⟨-, -, -, hm_int_muX, -, hb_int_muX, hmb_nonneg, -⟩ :=
    Input2OrdinaryPhysicalDensities181.ordinary_physical_densities d hs u K hK hB hu
  have hm_int_nu : Integrable m nu := hm_int_muX.restrict
  have hb_int_nu : Integrable b nu := hb_int_muX.restrict
  let R : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let X : (Fin 3 → ℝ) → Fin 3 → CValue → CValue := fun x j z =>
    Ri x (fderiv ℝ (fun p : Fin 3 → ℝ => R p z) x (Pi.single j 1))
  let WN : (Fin 3 → ℝ) → CValue → CValue := fun x z =>
    (Finset.univ.sum fun j : Fin 3 => G j (X x j z)) +
      Ri x (KWPairConsumer330.potential d x (R x z)) -
      (x 2)⁻¹ • M z
  let F : X3 → CValue := fun x => Ri x (g0 x) - WN x (w x)
  let alpha : CValue → CValue := Input2OrdinaryModelPolynomial141.alphaC
  let beta : CValue → CValue := Input2OrdinaryModelCurrent141.betaC
  let Sforce : X3 → ℝ := fun x =>
    (2 / x 2) * (‖w x‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖alpha (alpha (w x)) - w x‖ ^ 2) +
      2 * (⟪beta (-(G 2 (F x))), w x⟫_ℂ).re
  obtain ⟨hq_test_int, hS_test_int, hcancel⟩ :
      Integrable (fun x : X3 => deriv phi (x 2) * q x) nu ∧
        Integrable (fun x : X3 => phi (x 2) * Sforce x) nu ∧
        (∫ x : X3, deriv phi (x 2) * q x ∂nu) =
          -(∫ x : X3, phi (x 2) * Sforce x ∂nu) :=
    Input2OrdinaryHeightCurrent182.ordinary_height_current
      d hs u K hK hB hu h hh phi hphi_smooth hphi_cs hphi_sub
  have hphi_cont : Continuous phi := hphi_smooth.continuous
  obtain ⟨Cphi, hCphi⟩ :=
    (hphi_cs : IsCompact (tsupport phi)).exists_bound_of_continuousOn hphi_cont.continuousOn
  let Mphi : ℝ := max Cphi 0
  have hMphi_nonneg : 0 ≤ Mphi := le_max_right Cphi 0
  have hphi_le : ∀ y : ℝ, phi y ≤ Mphi := by
    intro y
    by_cases hy : y ∈ tsupport phi
    · have h1 : ‖phi y‖ ≤ Cphi := hCphi y hy
      have h2 : phi y ≤ ‖phi y‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self (phi y)
      exact (h2.trans h1).trans (le_max_left Cphi 0)
    · rw [image_eq_zero_of_nmem_tsupport hy]
      exact hMphi_nonneg
  have hphi_x2_meas : Measurable (fun x : X3 => phi (x 2)) :=
    hphi_cont.measurable.comp (measurable_pi_apply (2 : Fin 3))
  have hb_test_aesm : AEStronglyMeasurable (fun x : X3 => phi (x 2) * b x) nu :=
    (hphi_x2_meas.aestronglyMeasurable.smul hb_int_nu.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x => smul_eq_mul (phi (x 2)) (b x))
  have hb_test_int : Integrable (fun x : X3 => phi (x 2) * b x) nu := by
    refine (hb_int_nu.const_mul Mphi).mono' hb_test_aesm
      (Filter.Eventually.of_forall fun x => ?_)
    have hpb_nonneg : 0 ≤ phi (x 2) * b x :=
      mul_nonneg (hphi_nonneg (x 2)) (hmb_nonneg x).2
    rw [Real.norm_eq_abs, abs_of_nonneg hpb_nonneg]
    exact mul_le_mul_of_nonneg_right (hphi_le (x 2)) (hmb_nonneg x).2
  obtain ⟨lo, hi, hlo_pos, -, -, hphi_sub_lohi⟩ :=
    Input2OrdinaryHeightTestGeometry181.exists_strict_strip hh hphi_cs hphi_sub
  have hphi_div_meas : Measurable (fun x : X3 => phi (x 2) / x 2) :=
    hphi_x2_meas.div (measurable_pi_apply (2 : Fin 3))
  have hm_test_aesm : AEStronglyMeasurable (fun x : X3 => phi (x 2) * (m x / x 2)) nu := by
    refine (hphi_div_meas.aestronglyMeasurable.smul hm_int_nu.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x => ?_)
    show (phi (x 2) / x 2) * m x = phi (x 2) * (m x / x 2)
    ring
  have hm_test_int : Integrable (fun x : X3 => phi (x 2) * (m x / x 2)) nu := by
    refine (hm_int_nu.const_mul (Mphi / lo)).mono' hm_test_aesm
      (Filter.Eventually.of_forall fun x => ?_)
    have hm_nonneg : 0 ≤ m x := (hmb_nonneg x).1
    have hMlo_nonneg : 0 ≤ Mphi / lo := div_nonneg hMphi_nonneg hlo_pos.le
    by_cases hx : x 2 ∈ tsupport phi
    · have hx_lo : lo < x 2 := (hphi_sub_lohi hx).1
      have hx_pos : 0 < x 2 := hlo_pos.trans hx_lo
      have hmy_nonneg : 0 ≤ m x / x 2 := div_nonneg hm_nonneg hx_pos.le
      have hpm_nonneg : 0 ≤ phi (x 2) * (m x / x 2) :=
        mul_nonneg (hphi_nonneg (x 2)) hmy_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hpm_nonneg]
      have h1 : lo * (m x / x 2) ≤ m x := by
        calc lo * (m x / x 2)
            ≤ x 2 * (m x / x 2) := mul_le_mul_of_nonneg_right hx_lo.le hmy_nonneg
          _ = m x := mul_div_cancel₀ (m x) (ne_of_gt hx_pos)
      have h2 : phi (x 2) * (lo * (m x / x 2)) ≤ Mphi * m x :=
        mul_le_mul (hphi_le (x 2)) h1 (mul_nonneg hlo_pos.le hmy_nonneg) hMphi_nonneg
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlo_pos.le)
      have hlo_ne : lo ≠ 0 := ne_of_gt hlo_pos
      have lhs_eq : lo⁻¹ * (phi (x 2) * (lo * (m x / x 2))) =
          (lo⁻¹ * lo) * (phi (x 2) * (m x / x 2)) := by ring
      have rhs_eq : lo⁻¹ * (Mphi * m x) = (Mphi / lo) * m x := by ring
      rw [lhs_eq, inv_mul_cancel₀ hlo_ne, one_mul, rhs_eq] at h3
      exact h3
    · rw [image_eq_zero_of_nmem_tsupport hx, zero_mul, norm_zero]
      exact mul_nonneg hMlo_nonneg hm_nonneg
  have hpos_muX : ∀ᵐ x ∂muX, 0 < x 2 := by
    have hm : MeasurableSet {x : X3 | 0 < x 2} :=
      measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))
    exact ae_restrict_mem hm
  have hlt_h_nu : ∀ᵐ x ∂nu, x 2 < h := by
    have hm : MeasurableSet {x : X3 | x 2 < h} :=
      measurableSet_lt (measurable_pi_apply (2 : Fin 3)) measurable_const
    exact ae_restrict_mem hm
  have hqx : ∀ x : X3, (![bproj x 1, bproj x 2, x 2] : Fin 3 → ℝ) = x := by
    intro x
    ext i
    fin_cases i <;> rfl
  have halpha0 : alpha 0 = 0 := by
    have h0 := Input2OrdinaryModelCurrent141.alphaC_sub 0 0
    rw [sub_self, sub_self] at h0
    exact h0
  have hae_lower :
      (fun x : X3 =>
        ((3 : ℝ) / 2) * (phi (x 2) * (m x / x 2)) - phi (x 2) * b x) ≤ᵐ[nu]
        (fun x : X3 => phi (x 2) * Sforce x) := by
    filter_upwards [ae_restrict_of_ae hpos_muX, hlt_h_nu, ae_restrict_of_ae hu] with
      x hy0 hyh hxu
    have hS_lower : ((3 : ℝ) / 2) * (m x / x 2) - b x ≤ Sforce x := by
      by_cases hxK : x ∈ K
      · have hcs : c x ^ 2 + (-(s x)) ^ 2 = 1 := by
          rw [neg_sq]
          exact ((Input2OrdinaryPhaseRegularity142.ordinary_phase_regularity d).1
            x (hB x hxK)).2.2.1
        have hw_eq : ‖w x‖ = ‖u0 x‖ :=
          Input2OrdinaryPhaseAlgebra139.norm_R (c x) (-(s x)) hcs (u0 x)
        have hv_eq : ‖Ri x (g0 x)‖ = ‖g0 x‖ :=
          Input2OrdinaryPhaseAlgebra139.norm_R (c x) (-(s x)) hcs (g0 x)
        have hWN_smul : ‖x 2 • WN x (w x)‖ ≤ ((1 : ℝ) / 4) * ‖w x‖ := by
          have h0 := hWN_bound (bproj x) ⟨x, hxK, rfl⟩ (x 2) hy0 hyh (w x)
          rwa [hqx x] at h0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy0] at hWN_smul
        have hr_bound : ‖WN x (w x)‖ ≤ (((1 : ℝ) / 4) / x 2) * ‖w x‖ := by
          have h1 := mul_le_mul_of_nonneg_left hWN_smul (inv_nonneg.mpr hy0.le)
          have hy_ne : x 2 ≠ 0 := ne_of_gt hy0
          have lhs_eq : (x 2)⁻¹ * (x 2 * ‖WN x (w x)‖) =
              ((x 2)⁻¹ * x 2) * ‖WN x (w x)‖ := by ring
          have rhs_eq : (x 2)⁻¹ * (((1 : ℝ) / 4) * ‖w x‖) =
              (((1 : ℝ) / 4) / x 2) * ‖w x‖ := by ring
          rw [lhs_eq, inv_mul_cancel₀ hy_ne, one_mul, rhs_eq] at h1
          exact h1
        have hcur := Input2OrdinaryCurrentLower182.current_lower_of_remainder
          (x 2) ((1 : ℝ) / 4) hy0 (by norm_num) (w x) (Ri x (g0 x)) (WN x (w x)) hr_bound
        have h_lhs :
            (2 - 2 * ((1 : ℝ) / 4)) * (‖w x‖ ^ 2 / x 2) -
              2 * ‖Ri x (g0 x)‖ * ‖w x‖ =
              ((3 : ℝ) / 2) * (m x / x 2) - b x := by
          dsimp only [m, b]
          rw [hw_eq, hv_eq]
          ring
        exact h_lhs ▸ hcur
      · have hu0_zero : u0 x = 0 := hxu hxK
        have hw0 : w x = 0 := by
          dsimp only [w, Ri]
          rw [hu0_zero]
          exact Input2OrdinaryActionConjugation143.Rc_zero (c x) (-(s x))
        have hm0 : m x = 0 := by
          dsimp only [m]
          rw [hu0_zero, norm_zero]
          ring
        have hb0 : b x = 0 := by
          dsimp only [b]
          rw [hu0_zero, norm_zero]
          ring
        have hS0 : Sforce x = 0 := by
          dsimp only [Sforce]
          rw [hw0, halpha0, halpha0, sub_self, norm_zero, inner_zero_right, Complex.zero_re]
          ring
        rw [hm0, hb0, hS0]
        norm_num
    have hmul := mul_le_mul_of_nonneg_left hS_lower (hphi_nonneg (x 2))
    linarith [show phi (x 2) * (((3 : ℝ) / 2) * (m x / x 2) - b x) =
        ((3 : ℝ) / 2) * (phi (x 2) * (m x / x 2)) - phi (x 2) * b x by ring]
  have hint_le :
      (∫ x : X3, (((3 : ℝ) / 2) * (phi (x 2) * (m x / x 2)) - phi (x 2) * b x) ∂nu) ≤
        ∫ x : X3, phi (x 2) * Sforce x ∂nu :=
    integral_mono_ae
      ((hm_test_int.const_mul ((3 : ℝ) / 2)).sub hb_test_int)
      hS_test_int hae_lower
  rw [integral_sub (hm_test_int.const_mul ((3 : ℝ) / 2)) hb_test_int,
    integral_const_mul ((3 : ℝ) / 2) (fun x : X3 => phi (x 2) * (m x / x 2))] at hint_le
  refine ⟨hm_test_int, hq_test_int, hb_test_int, ?_⟩
  linarith [hint_le, hcancel]
end Input2PhysicalWeakHeight182
