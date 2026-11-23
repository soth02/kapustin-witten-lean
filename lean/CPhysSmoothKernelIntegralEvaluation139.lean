import CPhysCartesianFourierInterchange065
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace CPhysSmoothKernelIntegralEvaluation139
theorem smooth_kernel_fderiv_apply_coordinate
    (K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24)
    (hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K))
    (x w : KWCPhys363.Cartesian) (k : Fin 24) :
    (fderiv ℝ (fun z : KWCPhys363.Cartesian =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), K z φ) x w) k =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun z : KWCPhys363.Cartesian => K z φ) x w) k := by
  -- Joint smoothness of (z, φ) ↦ K z φ makes the angle-parameterized derivative continuous.
  have hD : Continuous (fun za : KWCPhys363.Cartesian × ℝ =>
      fderiv ℝ (fun z : KWCPhys363.Cartesian => K z za.2) za.1) := by
    have haux : ContDiff ℝ (∞ : WithTop ℕ∞)
        (Function.uncurry (fun za : KWCPhys363.Cartesian × ℝ =>
          fun z : KWCPhys363.Cartesian => K z za.2)) :=
      hK.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact Continuous.fderiv haux continuous_fst (by simp)
  have hcont : Continuous
      (fun φ : ℝ => fderiv ℝ (fun z : KWCPhys363.Cartesian => K z φ) x) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hint : IntervalIntegrable
      (fun φ : ℝ => fderiv ℝ (fun z : KWCPhys363.Cartesian => K z φ) x)
      volume 0 (2 * Real.pi) :=
    hcont.intervalIntegrable _ _
  have hintw : IntervalIntegrable
      (fun φ : ℝ => fderiv ℝ (fun z : KWCPhys363.Cartesian => K z φ) x w)
      volume 0 (2 * Real.pi) :=
    ((ContinuousLinearMap.apply ℝ KWCPhys363.C24 w).continuous.comp hcont).intervalIntegrable _ _
  rw [(CPhysCartesianFourierInterchange065.smooth_kernel_integral_hasFDerivAt K hK x).fderiv,
    ContinuousLinearMap.intervalIntegral_apply hint w]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 24 => ℂ) k).intervalIntegral_comp_comm
    hintw).symm
end CPhysSmoothKernelIntegralEvaluation139
