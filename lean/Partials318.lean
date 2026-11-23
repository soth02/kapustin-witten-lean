import Assemble318
/-! Job 318: the operator-norm modulus in `PieceCover` follows from the four coordinate moduli (via
`clm_norm_le_sum`), so the residual can be stated in the per-partial form that HmuG's derivative clause controls. -/
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KWG2318
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S KWG1305S

theorem modulus_of_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 4 → ℝ) → E} {O : Set (Fin 4 → ℝ)}
    (h : ∀ i : Fin 4, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ O, ∀ z ∈ O, dist y z < δ →
      ‖fderiv ℝ F y (Pi.single i 1) - fderiv ℝ F z (Pi.single i 1)‖ < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ y ∈ O, ∀ z ∈ O, dist y z < δ → ‖fderiv ℝ F y - fderiv ℝ F z‖ < ε := by
  intro ε hε
  choose δ hδ hh using fun i => h i (ε / 5) (by positivity)
  refine ⟨Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i,
    fun y hy z hz hyz => ?_⟩
  have hi : ∀ i, dist y z < δ i := fun i =>
    lt_of_lt_of_le hyz (Finset.inf'_le _ (Finset.mem_univ i))
  calc ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ ∑ i, ‖(fderiv ℝ F y - fderiv ℝ F z) (Pi.single i 1)‖ :=
        clm_norm_le_sum _
    _ < ∑ _i : Fin 4, ε / 5 := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        rw [ContinuousLinearMap.sub_apply]; exact hh i y hy z hz (hi i)
    _ < ε := by simp; linarith

/-- `PieceCover` with the modulus required only coordinate-wise (the form HmuG's derivative clause speaks to). -/
def PieceCoverP (k : ℕ) (mu : ℝ) (v : MState k) : Prop :=
  ∀ x₀ ∈ Slab, ∃ n : ℕ, ∃ O : Fin n → Set Point, (∀ j, IsOpen (O j)) ∧ (∀ j, Convex ℝ (O j)) ∧
    (∀ j, closure (O j) ⊆ Slab) ∧ (⋃ j, closure (O j)) ∈ 𝓝 x₀ ∧
    ∀ j, ∀ i : Fin 4, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ O j, ∀ z ∈ O j, dist y z < δ →
      ‖fderiv ℝ (FwS k mu v) y (Pi.single i 1) - fderiv ℝ (FwS k mu v) z (Pi.single i 1)‖ < ε

theorem PieceCover_of_P {k : ℕ} {mu : ℝ} {v : MState k} (h : PieceCoverP k mu v) : PieceCover k mu v := by
  intro x₀ hx
  obtain ⟨n, O, hO, hcv, hsub, hcov, hu⟩ := h x₀ hx
  exact ⟨n, O, hO, hcv, hsub, hcov, fun j => modulus_of_partials (hu j)⟩

/-- Card (i), conditional on the coordinate-wise named obligation. -/
theorem HmuS_sub_HmuS2_of_piecesP {k : ℕ} {mu : ℝ} (h : ∀ v ∈ HmuS k mu, PieceCoverP k mu v) :
    HmuS k mu ⊆ HmuS2 k mu :=
  HmuS_sub_HmuS2_of_pieces fun v hv => PieceCover_of_P (h v hv)

end KWG2318
