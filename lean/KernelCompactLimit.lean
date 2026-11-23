import KernelPointwise
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The singular limit of the literal regularized kernel against compact
continuous scalar tests. The pole majorant is proved, not supplied. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelCompactLimit
open KWTargetPerturbation KWDiracKernel KWKernelPointwise KWKernelProductMajorant
open MeasureTheory Set Filter
open scoped Topology

theorem kernel_measurable (epsilon : ℝ) (r c : Fin 8) :
    Measurable (fun x : Point=>kernel epsilon x r c) :=
  (numerator_smooth r c).continuous.measurable.div
    ((denominator_smooth epsilon).continuous.measurable.pow_const 2)

theorem compact_kernel_majorant (f : Point→ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ R C : ℝ,0≤C ∧ ∀epsilon:ℝ,∀r c:Fin 8,
      ∀ᵐx:Point,‖kernel epsilon x r c*f x‖≤(4*C)*productMajorant R x := by
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hc
  obtain ⟨R,hR⟩ := hc.isBounded.subset_ball (0:Point)
  have hCp : 0≤C := (norm_nonneg (f 0)).trans (hC 0)
  refine ⟨R,C,hCp,?_⟩
  intro epsilon r c
  filter_upwards [ae_coordinates_nonzero] with x hx
  by_cases hfx : f x=0
  · simp only [hfx,mul_zero,norm_zero]
    exact mul_nonneg (by positivity) (product_nonneg R x)
  · have hxr : ‖x‖≤R := by
      have hh := hR (subset_tsupport f hfx)
      exact (by simpa [Metric.mem_ball,dist_zero_right] using hh : ‖x‖<R).le
    have hxn : x≠0 := by intro h; exact hx 0 (by simp [h])
    rw [norm_mul,Real.norm_eq_abs]
    have hk := (kernel_bound epsilon x hxn r c).trans
      (mul_le_mul_of_nonneg_left (inverse_cube_bound R x hxr hx) (by norm_num))
    calc
      _ ≤ (4*productMajorant R x)*C :=
        mul_le_mul hk (hC x) (norm_nonneg _)
          (mul_nonneg (by norm_num) (product_nonneg R x))
      _ = _ := by ring

theorem compact_kernel_integrable (epsilon : ℝ) (r c : Fin 8)
    (f : Point→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x : Point=>kernel epsilon x r c*f x) := by
  obtain ⟨R,C,_hC,hbound⟩ := compact_kernel_majorant f hf hc
  exact ((product_integrable R).const_mul (4*C)).mono'
    ((kernel_measurable epsilon r c).mul hf.measurable).aestronglyMeasurable
    (hbound epsilon r c)

theorem compact_kernel_limit (r c : Fin 8) (f : Point→ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun epsilon:ℝ=>∫x:Point,kernel epsilon x r c*f x)
      (𝓝 0) (𝓝 (∫x:Point,kernel 0 x r c*f x)) := by
  obtain ⟨R,C,_hC,hbound⟩ := compact_kernel_majorant f hf hc
  apply tendsto_integral_filter_of_dominated_convergence ((4*C) • productMajorant R)
  · exact Eventually.of_forall (fun e=>
      ((kernel_measurable e r c).mul hf.measurable).aestronglyMeasurable)
  · exact Eventually.of_forall (fun e=>hbound e r c)
  · exact (product_integrable R).const_mul (4*C)
  · filter_upwards [ae_coordinates_nonzero] with x hx
    have hxn : x≠0 := by intro h; exact hx 0 (by simp [h])
    exact (kernel_tendsto_zero x hxn r c).mul tendsto_const_nhds

end KWKernelCompactLimit
