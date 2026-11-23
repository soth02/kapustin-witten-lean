import CPhysSphericalLogChartDeriv113
import CPhysSphericalLogChartInj113
import CPhysSphericalLogChartCover113
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace CPhysSphericalLogLintegral113
theorem spherical_log_lintegral (g : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∫⁻ z in {z : Fin 3 → ℝ | 0 < z 2}, g z =
      ∫⁻ ξ in {ξ : Fin 3 → ℝ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi},
        ENNReal.ofReal (Real.exp (3 * ξ 0)) *
          g (Real.exp (ξ 0) •
            ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
              Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]) := by
  classical
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ξ => Real.exp (ξ 0) •
    ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
      Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]
  let S : Set (Fin 3 → ℝ) :=
    {ξ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi}
  obtain ⟨hS, hinj, hrange⟩ :=
    CPhysSphericalLogChartInj113.spherical_log_chart_injOn
  have hderiv : ∀ ξ ∈ S,
      HasFDerivWithinAt Φ (fderiv ℝ Φ ξ) S ξ ∧
        |(fderiv ℝ Φ ξ).det| = Real.exp (3 * ξ 0) := by
    intro ξ hξ
    obtain ⟨L, hL, hdet⟩ :=
      CPhysSphericalLogChartDeriv113.spherical_log_chart_fderiv ξ hξ.1 hξ.2.1
    have hL' : HasFDerivAt Φ L ξ := hL
    rw [hL'.fderiv]
    exact ⟨hL'.hasFDerivWithinAt, hdet⟩
  let P : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let K : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker P.toLinearMap
  have hK : K ≠ ⊤ := by
    intro heq
    have hm : (![0, 1, 0] : Fin 3 → ℝ) ∈ K := by rw [heq]; trivial
    change (![0, 1, 0] : Fin 3 → ℝ) 1 = 0 at hm
    norm_num at hm
  have hnull : volume {z : Fin 3 → ℝ | z 1 = 0} = 0 := by
    change volume (K : Set (Fin 3 → ℝ)) = 0
    exact Measure.addHaar_submodule volume K hK
  have hne : ∀ᵐ z : Fin 3 → ℝ ∂volume, z 1 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  have hsets : {z : Fin 3 → ℝ | 0 < z 2} =ᵐ[volume] Φ '' S := by
    filter_upwards [hne] with z hz
    apply propext
    constructor
    · intro hpos
      rcases CPhysSphericalLogChartCover113.spherical_log_chart_cover hpos with him | hplane
      · exact him
      · exact (hz hplane).elim
    · exact fun him => hrange him
  change ∫⁻ z in {z : Fin 3 → ℝ | 0 < z 2}, g z =
    ∫⁻ ξ in S, ENNReal.ofReal (Real.exp (3 * ξ 0)) * g (Φ ξ)
  rw [Measure.restrict_congr_set hsets]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun ξ hξ => (hderiv ξ hξ).1) hinj g]
  apply setLIntegral_congr_fun hS
  filter_upwards [] with ξ
  intro hξ
  rw [(hderiv ξ hξ).2]
end CPhysSphericalLogLintegral113
