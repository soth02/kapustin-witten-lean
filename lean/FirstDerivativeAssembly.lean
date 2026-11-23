import RegularizedPotentialDerivativeContinuous
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
set_option autoImplicit false
namespace KWFirstDerivativeAssembly
open KWTargetPerturbation KWDiracKernel KWKernelL8Potential KWKernelDerivativeBounds
open KWRegularizedPotentialDerivative
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

def coordinateMap (a : Fin 4 → Point → ℝ) (x : Point) : Point →L[ℝ] ℝ :=
  ∑ i : Fin 4, a i x • ContinuousLinearMap.proj i

theorem coordinateMap_single (a : Fin 4 → Point → ℝ) (x : Point) (i : Fin 4) :
    coordinateMap a x (Pi.single i 1) = a i x := by
  classical
  simp [coordinateMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply]

theorem coordinates_to_uniform_derivative (r c : Fin 8) (g : Point → ℝ)
    (hg : Integrable g) (hc : HasCompactSupport g) (a : Fin 4 → Point → ℝ)
    (ha : ∀i, TendstoUniformly
      (fun epsilon x => coordDeriv (potential epsilon r c g) x i) (a i) (𝓝[≠] (0:ℝ))) :
    TendstoUniformly (fun epsilon => potentialDerivative epsilon r c g)
      (coordinateMap a) (𝓝[≠] (0:ℝ)) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro e he
  have hi (i : Fin 4) : ∀ᶠ epsilon in 𝓝[≠] (0:ℝ), ∀x,
      dist (coordDeriv (potential epsilon r c g) x i) (a i x) < e/8 := by
    simpa only [dist_comm] using Metric.tendstoUniformly_iff.mp (ha i) (e/8) (by positivity)
  filter_upwards [eventually_all.mpr hi, self_mem_nhdsWithin] with epsilon hi heps
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  have hb : ‖potentialDerivative epsilon r c g x - coordinateMap a x‖ ≤ 4*(e/8) :=
    scalar_linear_norm_four _ _ (by positivity) (by
      intro i
      rw [ContinuousLinearMap.sub_apply, coordinateMap_single,
        ← (potential_hasFDerivAt epsilon heps r c g hg hc x).fderiv,
        ← coordinate_derivative_eq_fderiv
          (potential_hasFDerivAt epsilon heps r c g hg hc x).differentiableAt]
      exact le_of_lt (by simpa only [Real.dist_eq] using hi i x))
  exact hb.trans_lt (by linarith)

theorem singular_hasFDerivAt_of_coordinate_limits (r c : Fin 8) (g : Point → ℝ)
    (hg : Integrable g) (hc : HasCompactSupport g) (hg8 : MemLp g 8 volume)
    (a : Fin 4 → Point → ℝ)
    (ha : ∀i, TendstoUniformly
      (fun epsilon x => coordDeriv (potential epsilon r c g) x i) (a i) (𝓝[≠] (0:ℝ)))
    (x : Point) : HasFDerivAt (potential 0 r c g) (coordinateMap a x) x := by
  have hd := coordinates_to_uniform_derivative r c g hg hc a ha
  apply hasFDerivAt_of_tendstoUniformlyOnFilter
    (f := fun epsilon => potential epsilon r c g)
    (g := potential 0 r c g)
    (hd.tendstoUniformlyOnFilter.mono_right le_top)
  · apply Filter.Eventually.prod_mk (self_mem_nhdsWithin : ∀ᶠepsilon in 𝓝[≠] (0:ℝ),epsilon≠0)
      (Filter.Eventually.of_forall (fun (_ : Point) => True.intro)) |>.mono
    intro p hp
    exact potential_hasFDerivAt p.1 hp.1 r c g hg hc p.2
  · exact Eventually.of_forall (fun y =>
      (potential_limit r c g hg8 hg y).mono_left nhdsWithin_le_nhds)

theorem singular_C1_of_coordinate_limits (r c : Fin 8) (g : Point → ℝ)
    (hg : Integrable g) (hc : HasCompactSupport g) (hg8 : MemLp g 8 volume)
    (a : Fin 4 → Point → ℝ)
    (ha : ∀i, TendstoUniformly
      (fun epsilon x => coordDeriv (potential epsilon r c g) x i) (a i) (𝓝[≠] (0:ℝ))) :
    ContDiff ℝ 1 (potential 0 r c g) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨coordinateMap a, ?_, singular_hasFDerivAt_of_coordinate_limits r c g hg hc hg8 a ha⟩
  apply (coordinates_to_uniform_derivative r c g hg hc a ha).continuous
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact potentialDerivative_continuous epsilon he r c g hg hc

end KWFirstDerivativeAssembly
