import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Two `Lp` facts the finite-rank construction needs

* `Lp.coeFn_sum` — a finite sum of `L2` classes is represented a.e. by the
  pointwise sum of representatives (Mathlib has `Lp.coeFn_add` but no
  `Finset`-indexed version at the pinned commit);
* `Lp.norm_sq_eq_integral` — the squared `L2` norm is the integral of the
  squared pointwise norm, obtained from `L2.inner_def` (no `eLpNorm`
  manipulation).
-/

noncomputable section
namespace KWCLpTools

open MeasureTheory Filter
open scoped ENNReal

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite sum of `L2` classes is represented by the pointwise sum. -/
theorem coeFn_sum {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    (fun z => ((∑ i ∈ s, f i : Lp E 2 μ) : α → E) z) =ᵐ[μ]
      fun z => ∑ i ∈ s, ((f i : Lp E 2 μ) : α → E) z := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero E 2 μ] with z hz
      rw [hz]; rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with z h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- **The squared `L2` norm is the integral of the squared pointwise norm.** -/
theorem norm_sq_eq_integral (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ z, ‖(g : α → E) z‖ ^ 2 ∂μ := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) g g
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => real_inner_self_eq_norm_sq _)

end KWCLpTools

#print axioms KWCLpTools.coeFn_sum
#print axioms KWCLpTools.norm_sq_eq_integral
