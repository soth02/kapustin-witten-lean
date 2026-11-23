import G2Red305
/-! Job 318 first test: the seam identification step of the 305 D5 route. If `F` is differentiable at a
seam point `x₀` and the derivative of `F` on an adjacent open convex cell `s` converges to `L` at `x₀`,
then `fderiv F x₀ = L` (via Mathlib's `hasFDerivWithinAt_closure_of_tendsto_fderiv` and uniqueness of
derivatives on the closed convex cell). -/
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KWG2318

theorem fderiv_eq_of_cell_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 4 → ℝ) → E} {s : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ} {L : (Fin 4 → ℝ) →L[ℝ] E}
    (hs : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty) (hx : x₀ ∈ closure s)
    (hd : DifferentiableOn ℝ F s) (hcont : ∀ y ∈ closure s, ContinuousWithinAt F s y)
    (hx0 : DifferentiableAt ℝ F x₀)
    (hL : Tendsto (fun y => fderiv ℝ F y) (𝓝[s] x₀) (𝓝 L)) : fderiv ℝ F x₀ = L := by
  have h1 : HasFDerivWithinAt F L (closure s) x₀ :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv hd hc hs hcont hL
  have hu : UniqueDiffOn ℝ (closure s) :=
    uniqueDiffOn_convex hc.closure (hne.mono (interior_maximal subset_closure hs))
  exact (hu x₀ hx).eq hx0.hasFDerivAt.hasFDerivWithinAt h1

end KWG2318
