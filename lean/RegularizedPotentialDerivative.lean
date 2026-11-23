import RegularizedPotentialDerivativeCore
import KernelDerivativeBounds

noncomputable section
set_option autoImplicit false
namespace KWRegularizedPotentialDerivative
open KWTargetPerturbation KWDiracKernel KWKernelL8Potential KWKernelDerivativeBounds
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Set
open scoped Topology ContDiff

def potentialDerivative (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ)
    (x : Point) : Point →L[ℝ] ℝ :=
  ∫ y, g y • fderiv ℝ (fun z => kernel epsilon z r c) (x-y)

theorem derivative_integrable (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) :
    Integrable (fun y => g y • fderiv ℝ (fun z => kernel epsilon z r c) (x-y)) :=
  compact_source_derivative_integrable _ g ((kernel_smooth epsilon he r c).of_le (by norm_num))
    hg hc x

theorem potential_hasFDerivAt (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) :
    HasFDerivAt (potential epsilon r c g) (potentialDerivative epsilon r c g x) x :=
  compact_source_hasFDerivAt _ g ((kernel_smooth epsilon he r c).of_le (by norm_num)) hg hc x

theorem coordinate_integrable (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4) :
    Integrable (fun y => coordDeriv (fun z => kernel epsilon z r c) (x-y) i * g y) := by
  have h := compact_source_smul_integrable g hg hc
    (fun y => coordDeriv (fun z => kernel epsilon z r c) (x-y) i)
    ((KWA3CoreIBP.D_smooth _ (kernel_smooth epsilon he r c) i).continuous.comp
      (continuous_const.sub continuous_id))
  simpa only [smul_eq_mul, mul_comm] using h

theorem potentialDerivative_coordinate (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4) :
    potentialDerivative epsilon r c g x (Pi.single i 1) =
      ∫ y, coordDeriv (fun z => kernel epsilon z r c) (x-y) i * g y := by
  rw [potentialDerivative, ContinuousLinearMap.integral_apply
    (derivative_integrable epsilon he r c g hg hc x)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [coordinate_derivative_eq_fderiv
    ((kernel_smooth epsilon he r c).differentiable (by norm_num) (x-y))]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]

theorem potential_coordinate_derivative (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4) :
    coordDeriv (potential epsilon r c g) x i =
      ∫ y, coordDeriv (fun z => kernel epsilon z r c) (x-y) i * g y := by
  rw [coordinate_derivative_eq_fderiv
    (potential_hasFDerivAt epsilon he r c g hg hc x).differentiableAt,
    (potential_hasFDerivAt epsilon he r c g hg hc x).fderiv]
  exact potentialDerivative_coordinate epsilon he r c g hg hc x i

end KWRegularizedPotentialDerivative
