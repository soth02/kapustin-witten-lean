import Input1DiskSquareTransfer1579
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
open scoped ContDiff
noncomputable section
namespace Input1ConeFieldSmooth061

theorem normalized_mem_disk (x : Space) (hx : 0 < x 2) :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1] ∈ B := by
  have hne : x ≠ 0 := by intro h; simpa [h] using hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hne
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Space) 1 := by
    simp [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), ne_of_gt hn]
  exact diskCoordinates_mem_B ⟨‖x‖⁻¹ • x, hs⟩ (by
    change 0 < ‖x‖⁻¹ * x 2
    exact mul_pos (inv_pos.mpr hn) hx)

theorem cone_field_smooth (lambda : ℝ) (H : E → V) (hH : ContDiffOn ℝ ∞ H B) :
    ContDiffOn ℝ ∞
      (fun x : Space => ‖x‖ ^ (-lambda) • frame (-1) (‖x‖⁻¹ • x)
        (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1])))
      {x : Space | 0 < x 2} := by
  intro x hx
  have hne : x ≠ 0 := by intro h; simpa [h] using hx
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hnorm : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖) x := contDiffAt_norm ℝ hne
  have hN : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖⁻¹ • x) x :=
    (hnorm.inv hn).smul contDiffAt_id
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun x : Space => (‖x‖⁻¹ • x) i) x :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp x hN
  have hP : ContDiffAt ℝ ∞ (fun x : Space =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1]) x := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
  have hB : IsOpen B := isOpen_lt continuous_norm continuous_const
  have hHP := (hH.contDiffAt (hB.mem_nhds (normalized_mem_disk x hx))).comp x hP
  have hframe : ContDiffAt ℝ ∞ (fun x : Space => frame (-1) (‖x‖⁻¹ • x)
      (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1]))) x := by
    exact ((hc 2).smul hHP).add
      (((contDiffAt_const.mul (hc 0)).smul (gamma1.contDiff.contDiffAt.comp x hHP))) |>.add
      ((contDiffAt_const.mul (hc 1)).smul (gamma2.contDiff.contDiffAt.comp x hHP))
  exact ((hnorm.rpow_const_of_ne hn).smul hframe).contDiffWithinAt

end Input1ConeFieldSmooth061
