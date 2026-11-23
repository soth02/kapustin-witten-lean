import DiracMassScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation MeasureTheory Filter Set
open scoped Topology

theorem compact_test_bound (g : Point → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) :
    ∃ C : ℝ,0 ≤ C ∧ ∀x,|g x| ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · have hz : g x=0 := by
      by_contra hne
      exact hx (subset_closure hne)
    rw [hz,abs_zero]
    exact le_max_right _ _

/-- After the exact spatial rescaling, an ordinary dominated convergence
argument supplies the limit. Compact support is used to obtain a bound on g,
not to truncate or modify the positive mass density. -/
theorem scaled_test_tendsto (x : Point) (g : Point → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun epsilon : ℝ => ∫z:Point,massDensity z*g (x-epsilon • z))
      (𝓝 0) (𝓝 (kernelMass*g x)) := by
  obtain ⟨C,hC,hbound⟩ := compact_test_bound g hg hc
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := 𝓝 (0:ℝ))
    (F := fun (epsilon : ℝ) (z : Point) => massDensity z*g (x-epsilon • z))
    (f := fun z : Point => massDensity z*g x)
    (bound := fun z : Point => massDensity z*C)
    (Eventually.of_forall (fun epsilon =>
      (mass_density_smooth.continuous.mul
        (hg.comp (continuous_const.sub (continuous_const.smul continuous_id)))).aestronglyMeasurable))
    (Eventually.of_forall (fun epsilon => Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mass_density_positive z)]
      exact mul_le_mul_of_nonneg_left (hbound _) (mass_density_positive z).le)))
    (mass_density_integrable.mul_const C)
    (Eventually.of_forall (fun z => by
      have hp : Tendsto (fun epsilon : ℝ => x-epsilon • z) (𝓝 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.sub ((tendsto_id : Tendsto (fun e:ℝ=>e) (𝓝 0) (𝓝 0)).smul_const z)
      exact tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hp)))
  simpa only [integral_mul_const,kernelMass] using h

theorem normalized_test_change_variables (epsilon : ℝ) (he : 0 < epsilon)
    (x : Point) (g : Point → ℝ) :
    (∫y:Point,normalizedMass epsilon (x-y)*g y) =
      (∫z:Point,massDensity z*g (x-epsilon • z))/kernelMass := by
  unfold normalizedMass
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div,regularized_test_change_variables epsilon he]

/-- The actual normalized regularized kernel density converges to a point
mass for every continuous compact test. No desired limit is assumed. -/
theorem normalized_approximate_identity (x : Point) (g : Point → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun epsilon : ℝ => ∫y:Point,normalizedMass epsilon (x-y)*g y)
      (𝓝[>] 0) (𝓝 (g x)) := by
  have hs := ((scaled_test_tendsto x g hg hc).div_const kernelMass).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hv : kernelMass*g x/kernelMass=g x := by
    field_simp [kernel_mass_positive.ne']
  rw [hv] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact (normalized_test_change_variables epsilon he x g).symm

/-- The unnormalized limit matches the right side of the certified090
compact-test pairing, including its strictly positive, finite actual mass. -/
theorem regularized_approximate_identity (x : Point) (g : Point → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun epsilon : ℝ => ∫y:Point,regularizedMass epsilon (x-y)*g y)
      (𝓝[>] 0) (𝓝 (kernelMass*g x)) := by
  have hs := (scaled_test_tendsto x g hg hc).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact (regularized_test_change_variables epsilon he x g).symm

end KWDiracKernel
