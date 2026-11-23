import NewtonMassScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual three-dimensional positive mass converges to point evaluation.
This is the limit that will recover an actual scalar Hessian. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open MeasureTheory Filter Set
open scoped Topology

theorem compact_test_bound (g : Spatial→ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃C : ℝ,0≤C ∧ ∀x,|g x|≤C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : x∈tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · have hz : g x=0 := by
      by_contra hn
      exact hx (subset_closure hn)
    rw [hz,abs_zero]
    exact le_max_right _ _

theorem scaled_test_tendsto (x : Spatial) (g : Spatial→ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun epsilon : ℝ=>∫z : Spatial,massDensity z*g (x-epsilon • z))
      (𝓝 0) (𝓝 (newtonMass*g x)) := by
  obtain ⟨C,hC,hbound⟩ := compact_test_bound g hg hc
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=𝓝 (0:ℝ))
    (F:=fun (epsilon : ℝ) (z : Spatial)=>massDensity z*g (x-epsilon • z))
    (f:=fun z : Spatial=>massDensity z*g x)
    (bound:=fun z : Spatial=>massDensity z*C)
    (Eventually.of_forall (fun epsilon=>
      (mass_density_continuous.mul
        (hg.comp (continuous_const.sub (continuous_const.smul continuous_id)))).aestronglyMeasurable))
    (Eventually.of_forall (fun epsilon=>Eventually.of_forall (fun z=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mass_density_positive z)]
      exact mul_le_mul_of_nonneg_left (hbound _) (mass_density_positive z).le)))
    (mass_density_integrable.mul_const C)
    (Eventually.of_forall (fun z=>by
      have hp : Tendsto (fun epsilon : ℝ=>x-epsilon • z) (𝓝 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_id : Tendsto (fun e : ℝ=>e) (𝓝 0) (𝓝 0)).smul_const z)
      exact tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hp)))
  simpa only [integral_mul_const,newtonMass] using h

theorem regularized_approximate_identity (x : Spatial) (g : Spatial→ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun epsilon : ℝ=>∫y : Spatial,regularizedMass epsilon (x-y)*g y)
      (𝓝[>] 0) (𝓝 (newtonMass*g x)) := by
  have hs := (scaled_test_tendsto x g hg hc).mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact (regularized_test_change_variables epsilon he x g).symm

theorem regularized_center_identity (g : Spatial→ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun epsilon : ℝ=>∫y : Spatial,regularizedMass epsilon y*g y)
      (𝓝[>] 0) (𝓝 (newtonMass*g 0)) := by
  simpa only [zero_sub,regularized_mass_even] using regularized_approximate_identity 0 g hg hc

end KWNewtonKernel
