import Input2PhysicalWeakHeight182
import Input2DirectSpatialWeakMass180
import Input2OrdinaryPhysicalDensities181
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff Topology InnerProductSpace ComplexInnerProductSpace
namespace Input2OrdinaryGlobalMass837
theorem ordinary_global_inverse_height_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hB : ∀ x ∈ K, 0 < KWTargetApproximation.boundaryModulus d ![0,x 0,x 1])
    (hu : ∀ᵐ x ∂muX, x ∉ K → ((u : Carrier muX) : X3 → CValue) x = 0) :
    Integrable (fun x : X3 => ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 / x 2) muX := by
  obtain ⟨h, hh, hweak_all⟩ :=
    Input2PhysicalWeakHeight182.physical_weak_height_inequality d hs K hK hB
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
  let Ch : Set X3 := {x : X3 | x 2 < h}
  let nu : Measure X3 := muX.restrict Ch
  have hweak_u := hweak_all u hu
  obtain ⟨-, -, -, hm_muX, hq_muX, hb_muX, hmb_nonneg, hqm_muX⟩ :=
    Input2OrdinaryPhysicalDensities181.ordinary_physical_densities d hs u K hK hB hu
  have hm_nu : Integrable m nu := hm_muX.restrict
  have hq_nu : Integrable q nu := hq_muX.restrict
  have hb_nu : Integrable b nu := hb_muX.restrict
  have hm0_nu : ∀ᵐ x ∂nu, 0 ≤ m x :=
    Filter.Eventually.of_forall fun x => (hmb_nonneg x).1
  have hb0_nu : ∀ᵐ x ∂nu, 0 ≤ b x :=
    Filter.Eventually.of_forall fun x => (hmb_nonneg x).2
  have hqm_nu : ∀ᵐ x ∂nu, |q x| ≤ m x :=
    ae_restrict_of_ae hqm_muX
  have hweak_ineq :
      ∀ phi : ℝ → ℝ,
        ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ Ioo 0 h → (∀ y : ℝ, 0 ≤ phi y) →
          (3 / 2 : ℝ) * (∫ x : X3, phi (x 2) * (m x / x 2) ∂nu) ≤
            -(∫ x : X3, deriv phi (x 2) * q x ∂nu) +
              (∫ x : X3, phi (x 2) * b x ∂nu) :=
    fun phi hphi_smooth hphi_cs hphi_sub hphi_nonneg =>
      (hweak_u phi hphi_smooth hphi_cs hphi_sub hphi_nonneg).2.2.2
  have hcollar : Integrable (fun x : X3 => m x / x 2) nu :=
    Input2DirectSpatialWeakMass180.inverse_height_mass_of_weak_tests_at_three_halves
      h hh m q b hm_nu hq_nu hb_nu hm0_nu hb0_nu hqm_nu hweak_ineq
  have hCh_meas : MeasurableSet Ch :=
    measurableSet_lt (measurable_pi_apply (2 : Fin 3)) measurable_const
  let nu_tail : Measure X3 := muX.restrict Chᶜ
  have hm_tail : Integrable m nu_tail := hm_muX.restrict
  have htail_aesm : AEStronglyMeasurable (fun x : X3 => m x / x 2) nu_tail :=
    Input2WeakMassRegularizedBound180.aestronglyMeasurable_div_height hm_tail.aestronglyMeasurable
  have hCh_compl : ∀ᵐ x ∂nu_tail, x ∈ Chᶜ := ae_restrict_mem hCh_meas.compl
  have htail : Integrable (fun x : X3 => m x / x 2) nu_tail := by
    refine (hm_tail.const_mul h⁻¹).mono' htail_aesm ?_
    filter_upwards [hCh_compl] with x hx
    have hx_not_lt : ¬ x 2 < h := hx
    have hx_ge : h ≤ x 2 := not_lt.mp hx_not_lt
    have hx_pos : 0 < x 2 := hh.trans_le hx_ge
    have hm_nn : 0 ≤ m x := (hmb_nonneg x).1
    have hdiv_nn : 0 ≤ m x / x 2 := div_nonneg hm_nn hx_pos.le
    rw [Real.norm_of_nonneg hdiv_nn, div_le_iff₀ hx_pos]
    have hh_ne : h ≠ 0 := ne_of_gt hh
    calc m x
        = (h⁻¹ * h) * m x := by rw [inv_mul_cancel₀ hh_ne, one_mul]
      _ = (h⁻¹ * m x) * h := by ring
      _ ≤ (h⁻¹ * m x) * x 2 :=
        mul_le_mul_of_nonneg_left hx_ge (mul_nonneg (inv_nonneg.mpr hh.le) hm_nn)
  have hsum : Integrable (fun x : X3 => m x / x 2) (muX.restrict Ch + muX.restrict Chᶜ) :=
    hcollar.add_measure htail
  rwa [Measure.restrict_add_restrict_compl hCh_meas] at hsum
end Input2OrdinaryGlobalMass837
