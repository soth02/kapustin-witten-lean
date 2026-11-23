import Potential459
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
noncomputable section
open MeasureTheory Pointwise
namespace KWHGrad609
open KWP7Ball459

/-- 578 VOL: real volume of a ball scales by r^3 in dimension 3. -/
theorem vol_ball (x : Space) (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal = r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal := by
  rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- 578 S4 (NEG): the positive half of a measurable set invariant under negation has at most
half its measure. -/
theorem half_shell (S : Set Space) (hS : MeasurableSet S) (hneg : ∀ x ∈ S, -x ∈ S) (e : Space) :
    2 * volume {x | x ∈ S ∧ 0 < (inner x e : ℝ)} ≤ volume S := by
  set P := {x | x ∈ S ∧ 0 < (inner x e : ℝ)}
  set Q := {x | x ∈ S ∧ (inner x e : ℝ) < 0}
  have hPQ : (-1 : ℝ) • P = Q := by
    ext x
    simp only [Set.mem_smul_set, P, Q, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨hy, hye⟩, rfl⟩
      refine ⟨by simpa using hneg y hy, ?_⟩
      rw [real_inner_smul_left]; linarith
    · rintro ⟨hx, hxe⟩
      refine ⟨-x, ⟨hneg x hx, ?_⟩, by simp⟩
      rw [inner_neg_left]; linarith
  have hQ : volume Q = volume P := by
    rw [← hPQ, Measure.addHaar_smul, finrank_euclideanSpace_fin]
    norm_num
  have hQm : MeasurableSet Q := by
    show MeasurableSet (S ∩ {x : Space | (inner x e : ℝ) < 0})
    exact hS.inter (isOpen_lt (f := fun x : Space => (inner x e : ℝ)) (g := fun _ => (0 : ℝ))
      (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hdisj : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hsub : P ∪ Q ⊆ S := Set.union_subset (fun x hx => hx.1) (fun x hx => hx.1)
  calc 2 * volume P = volume P + volume Q := by rw [hQ, two_mul]
    _ = volume (P ∪ Q) := (measure_union hdisj hQm).symm
    _ ≤ volume S := measure_mono hsub

end KWHGrad609
