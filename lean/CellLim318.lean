import SeamLim318
/-! Job 318: the one-cell limit (305 D5 obligation 1). In a complete codomain, a derivative that is uniformly
Cauchy on an open convex cell near `x₀` converges, and by `fderiv_eq_of_cell_limit` its limit is `fderiv F x₀`.
`clm_norm_le_sum` bounds the operator norm on `Fin 4 → ℝ` by the four partials, so coordinate bounds suffice. -/
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KWG2318

theorem cell_tendsto_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : (Fin 4 → ℝ) → E} {s : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ}
    (hs : IsOpen s) (hc : Convex ℝ s) (hx : x₀ ∈ closure s)
    (hd : DifferentiableOn ℝ F s) (hcont : ∀ y ∈ closure s, ContinuousWithinAt F s y)
    (hx0 : DifferentiableAt ℝ F x₀)
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ s, ∀ z ∈ s, dist y x₀ < δ → dist z x₀ < δ →
      ‖fderiv ℝ F y - fderiv ℝ F z‖ < ε) :
    Tendsto (fun y => fderiv ℝ F y) (𝓝[s] x₀) (𝓝 (fderiv ℝ F x₀)) := by
  haveI : (𝓝[s] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hne : s.Nonempty := by
    obtain ⟨y, hy⟩ := (this.nonempty_of_mem self_mem_nhdsWithin); exact ⟨y, hy⟩
  have hC : Cauchy (map (fun y => fderiv ℝ F y) (𝓝[s] x₀)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hu ε hε
    refine ⟨(fun y => fderiv ℝ F y) '' (s ∩ ball x₀ δ),
      image_mem_map (inter_mem_nhdsWithin s (ball_mem_nhds x₀ hδ)), ?_⟩
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    rw [dist_eq_norm]; exact h y hy z hz hy' hz'
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hC
  have e := fderiv_eq_of_cell_limit hs hc hne hx hd hcont hx0 hL
  rw [e]; exact hL

theorem clm_norm_le_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (Fin 4 → ℝ) →L[ℝ] E) : ‖A‖ ≤ ∑ i, ‖A (Pi.single i 1)‖ := by
  refine A.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ i, x i • (Pi.single i (1:ℝ) : Fin 4 → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖A x‖ = ‖∑ i, x i • A (Pi.single i 1)‖ := by
        conv_lhs => rw [hx]
        rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i, ‖x i • A (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * ‖A (Pi.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg _)
    _ = (∑ i, ‖A (Pi.single i 1)‖) * ‖x‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end KWG2318
