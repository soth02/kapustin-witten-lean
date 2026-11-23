import First301

/-!
Job 304, step 1: the harmonic amplitude/affine transport for the exact witness
`PoissonReflection166.hScaled a c A`, as its own module.  The proof text follows the
written construction of job 301 (PROOF.md, accepted in writing by review 301); the
open-set argument is now the fully qualified `Metric.isOpen_ball`.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace PoissonC1304
open PoissonC161

/-- Elementary amplitude adapter, on the actual open-set C2 class. -/
theorem lap_amplitude (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) (hx : x ∈ U) (A : ℝ) :
    KWP7Ball459.lap (fun y => A • f y) x = A * KWP7Ball459.lap f x := by
  have hfc : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun y => A • f y) =ᶠ[𝓝 x]
      (fun y => A • fderiv ℝ f y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_const_smul
      ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) A
  have hsecond := heq.fderiv_eq (𝕜 := ℝ)
  unfold KWP7Ball459.lap
  rw [hsecond, fderiv_const_smul hfd A]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The accepted unit interior clauses, transported along the accepted `same_unit`. -/
theorem unit_interior :
    ContDiffOn ℝ 2 PoissonReflection166.hUnit (Metric.ball (0 : E) 1) ∧
    ∀ x ∈ Metric.ball (0 : E) 1, KWP7Ball459.lap PoissonReflection166.hUnit x = 0 := by
  rw [← PoissonC1301.same_unit]
  exact PoissonInterior165.hUnit_interior

theorem affine_argument (a : ℝ) (c x : E) :
    -((1 / a) • c) + (1 / a) • x = (1 / a) • (x - c) := by
  rw [smul_sub]
  exact neg_add_eq_sub _ _

/-- Harmonic amplitude/affine transport: the first two C1 clauses for the exact witness. -/
theorem scaled_interior (a : ℝ) (c : E) (A : ℝ) (ha : 0 < a) :
    ContDiffOn ℝ 2 (PoissonReflection166.hScaled a c A) (Metric.ball c a) ∧
    ∀ x ∈ Metric.ball c a, KWP7Ball459.lap (PoissonReflection166.hScaled a c A) x = 0 := by
  let g : E → ℝ := fun x => PoissonReflection166.hUnit ((1 / a) • (x - c))
  have hmap : Set.MapsTo (fun x : E => (1 / a) • (x - c))
      (Metric.ball c a) (Metric.ball (0 : E) 1) := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using
      PoissonReflection166.scaled_argument_mem a c x ha hx
  have hg : ContDiffOn ℝ 2 g (Metric.ball c a) :=
    unit_interior.1.comp
      ((contDiff_const.smul (contDiff_id.sub contDiff_const)).contDiffOn) hmap
  have hs : PoissonReflection166.hScaled a c A = fun x => A • g x := rfl
  rw [hs]
  refine ⟨hg.const_smul A, ?_⟩
  intro x hx
  rw [lap_amplitude g (Metric.ball c a) Metric.isOpen_ball hg x hx A]
  have heq : g = fun y => PoissonReflection166.hUnit (-((1 / a) • c) + (1 / a) • y) := by
    funext y
    simp only [g, affine_argument]
  have hnorm := hmap hx
  have harg : -((1 / a) • c) + (1 / a) • x ∈ Metric.ball (0 : E) 1 := by
    simpa only [affine_argument] using hnorm
  have key := OpenGradient161.affine_lap PoissonReflection166.hUnit (-((1 / a) • c)) x (1 / a)
    (Metric.ball (0 : E) 1) Metric.isOpen_ball harg unit_interior.1
  have hlap : KWP7Ball459.lap g x =
      (1 / a) ^ 2 * KWP7Ball459.lap PoissonReflection166.hUnit (-((1 / a) • c) + (1 / a) • x) := by
    rw [heq]; exact key
  rw [hlap, unit_interior.2 _ harg, mul_zero, mul_zero]

end PoissonC1304
