import RegularizedPotentialDerivative
import KernelDerivativeMean

noncomputable section
set_option autoImplicit false
namespace KWRegularizedPotentialDerivative
open KWTargetPerturbation KWDiracKernel KWKernelL8Potential KWKernelDerivativeMean
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Set
open scoped Topology ContDiff

theorem reflected_derivative_integral (epsilon : ℝ) (r c : Fin 8)
    (g : Point → ℝ) (x : Point) (i : Fin 4) :
    (∫ y, coordDeriv (fun z => kernel epsilon z r c) (x-y) i * g y) =
      ∫ z, coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z) := by
  have h := integral_sub_left_eq_self
    (fun z : Point => coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) volume x
  simpa only [sub_sub_cancel] using h

theorem reflected_coordinate_integrable (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4) :
    Integrable (fun z => coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) := by
  have h := (coordinate_integrable epsilon he r c g hg hc x i).comp_sub_left x
  simpa only [sub_sub_cancel] using h

theorem cutoff_coordinate_integrable (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4)
    (eta : Point → ℝ) (heta : Continuous eta) :
    Integrable (fun z => eta z * coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) := by
  have h := compact_source_smul_integrable (fun z => g (x-z)) (hg.comp_sub_left x)
    (hc.comp_homeomorph (Homeomorph.subLeft x))
    (fun z => eta z * coordDeriv (fun z => kernel epsilon z r c) z i)
    (heta.mul (KWA3CoreIBP.D_smooth _ (kernel_smooth epsilon he r c) i).continuous)
  simpa only [smul_eq_mul, mul_comm] using h

theorem centered_coordinate_integrable (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4)
    (eta : Point → ℝ) (heta : ContDiff ℝ ∞ eta) (hec : HasCompactSupport eta) :
    Integrable (fun z => eta z * coordDeriv (fun z => kernel epsilon z r c) z i * (g (x-z)-g x)) := by
  simpa only [mul_sub] using
    (cutoff_coordinate_integrable epsilon he r c g hg hc x i eta heta.continuous).sub
      ((mean_integrable epsilon he eta heta hec i r c).mul_const (g x))

theorem exterior_coordinate_integrable (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4)
    (eta : Point → ℝ) (heta : Continuous eta) :
    Integrable (fun z => (1-eta z) * coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) := by
  simpa only [sub_mul, one_mul] using
    (reflected_coordinate_integrable epsilon he r c g hg hc x i).sub
      (cutoff_coordinate_integrable epsilon he r c g hg hc x i eta heta)

/-- The contact contribution has a positive sign. It is retained explicitly,
rather than silently discarded by a principal-value convention. -/
theorem potential_coordinate_centered (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4)
    (eta : Point → ℝ) (heta : ContDiff ℝ ∞ eta) (hec : HasCompactSupport eta) :
    coordDeriv (potential epsilon r c g) x i =
      (∫ z, eta z * coordDeriv (fun z => kernel epsilon z r c) z i * (g (x-z)-g x)) +
      (∫ z, (1-eta z) * coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) +
      mean epsilon eta i r c * g x := by
  rw [potential_coordinate_derivative epsilon he r c g hg hc x i,
    reflected_derivative_integral]
  have hbase := reflected_coordinate_integrable epsilon he r c g hg hc x i
  have hcut := cutoff_coordinate_integrable epsilon he r c g hg hc x i eta heta.continuous
  have hmean := (mean_integrable epsilon he eta heta hec i r c).mul_const (g x)
  have hfirst : (∫ z, eta z * coordDeriv (fun z => kernel epsilon z r c) z i * (g (x-z)-g x)) =
      (∫ z, eta z * coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) -
      mean epsilon eta i r c * g x := by
    simp only [mul_sub]
    rw [integral_sub hcut hmean, integral_mul_const]
    rfl
  have hsecond : (∫ z, (1-eta z) * coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) =
      (∫ z, coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) -
      (∫ z, eta z * coordDeriv (fun z => kernel epsilon z r c) z i * g (x-z)) := by
    simp only [sub_mul, one_mul]
    exact integral_sub hbase hcut
  rw [hfirst, hsecond]
  ring

end KWRegularizedPotentialDerivative
