import KernelCompactLimit
import Mathlib.Analysis.Convolution

/-! Local integrability of the literal kernel, including the origin.
The four-dimensional product majorant is inherited without changing norm
or volume conventions. No integrability at spatial infinity is claimed. -/
noncomputable section
set_option autoImplicit false
namespace KWKernelSourceDerivative
open KWTargetPerturbation KWDiracKernel KWKernelCompactLimit KWKernelPointwise
open KWKernelProductMajorant MeasureTheory Set Filter Metric

theorem actual_kernel_locallyIntegrable (epsilon : ℝ) (r c : Fin 8) :
    LocallyIntegrable (fun z : Point => kernel epsilon z r c) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:Point)
  apply (((product_integrable R).const_mul 4).integrableOn).mono'
    (kernel_measurable epsilon r c).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae (s := K) ae_coordinates_nonzero,
    ae_restrict_mem hK.measurableSet] with z hz hzK
  have hz0 : z≠0 := by intro h; exact hz 0 (by simp [h])
  have hzR : ‖z‖≤R := by
    exact (show ‖z‖<R by simpa only [mem_ball,dist_zero_right] using hR hzK).le
  rw [Real.norm_eq_abs]
  exact (kernel_bound epsilon z hz0 r c).trans
    (mul_le_mul_of_nonneg_left (inverse_cube_bound R z hzR hz) (by norm_num))

end KWKernelSourceDerivative
