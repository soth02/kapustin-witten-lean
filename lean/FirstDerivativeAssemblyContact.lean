import FirstDerivativeAssembly
import KernelDerivativeMean
import KernelDerivativeFar
import HolderCenteredMajorantConsumer

noncomputable section
set_option autoImplicit false
namespace KWFirstDerivativeAssembly
open KWTargetPerturbation KWDiracKernel KWKernelDerivativeMean KWKernelDerivativeFar
open KWHolderCenteredMajorant MeasureTheory Set Filter Metric
open scoped Topology ContDiff

def singularCoordinate (eta g : Point → ℝ) (r c : Fin 8) (i : Fin 4) (x : Point) : ℝ :=
  centeredIntegral 0 i r c eta g x + farDerivative 0 eta g i r c x +
    contactMean eta i r c * g x

def singularDerivative (eta g : Point → ℝ) (r c : Fin 8) : Point → Point →L[ℝ] ℝ :=
  coordinateMap (singularCoordinate eta g r c)

theorem contact_product_tendstoUniformly (eta g : Point → ℝ)
    (he : ContDiff ℝ ∞ eta) (hec : HasCompactSupport eta)
    (hg : Continuous g) (hgc : HasCompactSupport g) (i : Fin 4) (r c : Fin 8) :
    TendstoUniformly (fun epsilon x => mean epsilon eta i r c * g x)
      (fun x => contactMean eta i r c * g x) (𝓝[≠] (0:ℝ)) := by
  obtain ⟨B₀, hB₀⟩ := hgc.exists_bound_of_continuousOn hg.continuousOn
  let B := max B₀ 0
  have hB (x : Point) : ‖g x‖ ≤ B := by
    by_cases hx : g x=0
    · simp only [hx, norm_zero]
      exact le_max_right _ _
    · exact (hB₀ x (subset_tsupport g hx)).trans (le_max_left _ _)
  apply Metric.tendstoUniformly_iff.mpr
  intro e he0
  have ht : Tendsto (fun epsilon : ℝ =>
      |mean epsilon eta i r c - contactMean eta i r c| * B) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using ((mean_tendsto_contact eta he hec i r c).sub_const
      (contactMean eta i r c)).abs.mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds he0)] with epsilon heps
  intro x
  rw [Real.dist_eq, ←sub_mul, abs_mul]
  calc
    _ ≤ |contactMean eta i r c - mean epsilon eta i r c| * B :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hB x) (abs_nonneg _)
    _ < e := by simpa only [abs_sub_comm] using heps

end KWFirstDerivativeAssembly
