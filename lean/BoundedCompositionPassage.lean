import BoundedCompositionDerivative
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace KWBoundedComposition
open KWTargetPerturbation KWA3EuclideanCoordinates MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fixed-parameter nonlinear composition on the actual Euclidean state.
The source and derivative limits are strong L2; only the source needs
pointwise subsequence convergence. The same subsequence works for every G. -/
theorem bounded_composition_strongL2 {μ : Measure Point}
    {u : ℕ → Point → EuclideanState} {v : Point → EuclideanState}
    {w : Fin 4 → ℕ → Point → EuclideanState} {z : Fin 4 → Point → EuclideanState}
    (hu : StrongL2 μ u v) (hw : ∀ i, StrongL2 μ (w i) (z i))
    (hae : ∀ᵐ p ∂μ, Tendsto (fun n => u n p) atTop (𝓝 (v p)))
    (G : EuclideanState → F) (A : EuclideanState → EuclideanState →L[ℝ] F)
    (hG : ∀ x, HasFDerivAt G (A x) x) (hG0 : G 0 = 0)
    (hA : Continuous A) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖A x‖ ≤ M) :
    StrongL2 μ (fun n p => G (u n p)) (fun p => G (v p)) ∧
      (∀ i, StrongL2 μ (fun n p => A (u n p) (w i n p))
        (fun p => A (v p) (z i p))) ∧
      ∀ᵐ p ∂μ, Tendsto (fun n => G (u n p)) atTop (𝓝 (G (v p))) := by
  have hd : Differentiable ℝ G := fun x => (hG x).differentiableAt
  have hl : LipschitzWith ⟨M, hM0⟩ G :=
    lipschitzWith_of_nnnorm_fderiv_le hd (fun x => by
      change ‖fderiv ℝ G x‖ ≤ M
      rw [(hG x).fderiv]
      exact hM x)
  refine ⟨hu.lipschitz_comp hl hG0,
    fun i => bounded_derivative_strongL2 A hA M hM hu (hw i) hae, ?_⟩
  filter_upwards [hae] with p hp
  exact hd.continuous.continuousAt.tendsto.comp hp

end KWBoundedComposition
