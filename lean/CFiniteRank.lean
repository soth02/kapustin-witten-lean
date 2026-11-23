import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Finite-rank operators, dense verification of operator bounds

Three abstract steps used by the interior-compactness argument.  All three are
stated over abstract normed spaces so that no concrete `Lp` instance has to be
unfolded while they are proved.

* `isCompactOperator_of_range_le` — an operator whose values all lie in a
  **finite-dimensional** submodule of the codomain is a compact operator.  The
  proof is the honest one: the unit ball maps into the image of a closed ball
  of the finite-dimensional submodule, which is compact because a
  finite-dimensional normed space is proper.
* `opNorm_le_of_denseRange` — an operator bound `‖T x‖ ≤ c‖x‖` only has to be
  checked on a **dense** family; the set where it holds is closed.  This is the
  step that lets every estimate be verified on the literal compact slice core.
* `isCompactOperator_of_opNorm_tendsto` — compactness passes to operator-norm
  limits at an arbitrary rate (the `CCompactApprox` version is fixed to the
  rate `1/(n+1)`).
-/

noncomputable section
namespace KWCFiniteRank

open Filter Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Finite rank implies compact.**  If every value of the bounded operator
`f` lies in the finite-dimensional submodule `W`, then `f` is a compact
operator. -/
theorem isCompactOperator_of_range_le (f : E →L[ℝ] F) (W : Submodule ℝ F)
    [FiniteDimensional ℝ W] (hf : ∀ x, f x ∈ W) : IsCompactOperator f := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨closedBall 0 1, closedBall_mem_nhds 0 one_pos,
    W.subtypeL '' (closedBall 0 ‖f‖), (isCompact_closedBall _ _).image W.subtypeL.continuous, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨f x, hf x⟩, ?_, rfl⟩
  simp only [mem_closedBall, dist_zero_right]
  have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
  have h1 : ‖(⟨f x, hf x⟩ : W)‖ = ‖f x‖ := rfl
  rw [h1]
  calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ ≤ ‖f‖ * 1 := by
        exact mul_le_mul_of_nonneg_left hx1 (norm_nonneg f)
    _ = ‖f‖ := mul_one _

/-- **A bounded-operator estimate only has to be checked on a dense family.**
The set `{x | ‖T x‖ ≤ c ‖x‖}` is closed, so it contains the closure of any
subset of it. -/
theorem opNorm_le_of_denseRange {ι : Type*} (g : ι → E) (hd : DenseRange g)
    (T : E →L[ℝ] F) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖T (g i)‖ ≤ c * ‖g i‖) :
    ‖T‖ ≤ c := by
  refine T.opNorm_le_bound hc (fun x => ?_)
  have hclosed : IsClosed {y : E | ‖T y‖ ≤ c * ‖y‖} :=
    isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)
  have hsub : Set.range g ⊆ {y : E | ‖T y‖ ≤ c * ‖y‖} := Set.range_subset_iff.mpr h
  exact (hclosed.closure_subset_iff.mpr hsub) (hd x)

/-- The same statement for the pointwise form. -/
theorem norm_le_of_denseRange {ι : Type*} (g : ι → E) (hd : DenseRange g)
    (T : E →L[ℝ] F) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖T (g i)‖ ≤ c * ‖g i‖) (x : E) :
    ‖T x‖ ≤ c * ‖x‖ :=
  le_trans (T.le_opNorm x)
    (mul_le_mul_of_nonneg_right (opNorm_le_of_denseRange g hd T c hc h) (norm_nonneg x))

/-- **Compactness passes to operator-norm limits, at an arbitrary rate.** -/
theorem isCompactOperator_of_opNorm_tendsto [CompleteSpace F]
    (f : E →L[ℝ] F) (g : ℕ → E →L[ℝ] F) (hc : ∀ n, IsCompactOperator (g n))
    (hb : Tendsto (fun n => ‖g n - f‖) atTop (𝓝 0)) : IsCompactOperator f := by
  have hlim : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; exact hb
  exact isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hc)

/-- The convenient packaging actually used: a family of compact operators with
bounds `c n → 0`. -/
theorem isCompactOperator_of_bounds [CompleteSpace F]
    (f : E →L[ℝ] F) (g : ℕ → E →L[ℝ] F) (c : ℕ → ℝ)
    (hc : ∀ n, IsCompactOperator (g n))
    (hle : ∀ n, ‖g n - f‖ ≤ c n) (hnn : ∀ n, 0 ≤ c n)
    (hlim : Tendsto c atTop (𝓝 0)) : IsCompactOperator f := by
  refine isCompactOperator_of_opNorm_tendsto f g hc ?_
  exact squeeze_zero (fun n => norm_nonneg _) hle hlim

end KWCFiniteRank

#print axioms KWCFiniteRank.isCompactOperator_of_range_le
#print axioms KWCFiniteRank.opNorm_le_of_denseRange
#print axioms KWCFiniteRank.isCompactOperator_of_bounds
