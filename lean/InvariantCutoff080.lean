/-
Packet 080, helper lane A.

An explicit smooth, rotation-invariant, compactly supported scalar cutoff on
`KWA3StaticSlices.SpatialPoint = Fin 3 → ℝ`.

The cutoff is a product of two Mathlib `ContDiffBump`s:

* `chi080`, a bump on `ℝ` centred at `0` with plateau radius `1` and outer radius `2`,
  evaluated at the squared horizontal radius `z 0 ^ 2 + z 1 ^ 2`;
* `eta080`, a bump on `ℝ` centred at `1` with plateau radius `1/2` and outer radius `3/4`,
  evaluated at the height `z 2`.

Because the first factor sees only the rotation invariant `z 0 ^ 2 + z 1 ^ 2` and the
second only the height `z 2`, the product is invariant under the ACTUAL rotation
`KWActual070.rot070`, which is the standard rotation in the `(0,1)` plane fixing `z 2`.
-/
import ActualTraceData070
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false

noncomputable section

namespace KWCut080

open KWA3StaticSlices
open scoped ContDiff

/-- horizontal bump: centre `0`, `rIn = 1`, `rOut = 2` -/
noncomputable def chi080 : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- height bump: centre `1`, `rIn = 1/2`, `rOut = 3/4` -/
noncomputable def eta080 : ContDiffBump (1 : ℝ) := ⟨1/2, 3/4, by norm_num, by norm_num⟩

@[simp] theorem chi080_rIn : chi080.rIn = 1 := rfl
@[simp] theorem chi080_rOut : chi080.rOut = 2 := rfl
@[simp] theorem eta080_rIn : eta080.rIn = 1 / 2 := rfl
@[simp] theorem eta080_rOut : eta080.rOut = 3 / 4 := rfl

/-- The cutoff. -/
noncomputable def beta080 (z : SpatialPoint) : ℝ := chi080 (z 0 ^ 2 + z 1 ^ 2) * eta080 (z 2)

theorem beta080_apply (z : SpatialPoint) :
    beta080 z = chi080 (z 0 ^ 2 + z 1 ^ 2) * eta080 (z 2) := rfl

/-! ### Auxiliary vanishing lemmas -/

theorem chi080_eq_zero_of_le (t : ℝ) (ht : 0 ≤ t) (h : 2 ≤ t) : chi080 t = 0 := by
  refine ContDiffBump.zero_of_le_dist chi080 ?_
  rw [Real.dist_eq, sub_zero, chi080_rOut, abs_of_nonneg ht]
  exact h

theorem eta080_eq_zero_of_dist (t : ℝ) (h : 3 / 4 ≤ |t - 1|) : eta080 t = 0 := by
  refine ContDiffBump.zero_of_le_dist eta080 ?_
  rw [Real.dist_eq, eta080_rOut]
  exact h

/-! ### The five delivered theorems -/

theorem contDiff_beta080 : ContDiff ℝ (∞ : WithTop ℕ∞) beta080 := by
  have h0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => z 0) :=
    contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => z 1) :=
    contDiff_apply ℝ ℝ 1
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => z 2) :=
    contDiff_apply ℝ ℝ 2
  have hq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => z 0 ^ 2 + z 1 ^ 2) :=
    (h0.pow 2).add (h1.pow 2)
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => chi080 (z 0 ^ 2 + z 1 ^ 2)) :=
    (ContDiffBump.contDiff (n := ⊤) chi080).comp hq
  have he : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => eta080 (z 2)) :=
    (ContDiffBump.contDiff (n := ⊤) eta080).comp h2
  exact hc.mul he

theorem beta080_invariant (φ : ℝ) (z : SpatialPoint) :
    beta080 (KWActual070.rot070 φ z) = beta080 z := by
  have hs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have harg : (Real.cos φ * z 0 - Real.sin φ * z 1) ^ 2
      + (Real.sin φ * z 0 + Real.cos φ * z 1) ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    linear_combination (z 0 ^ 2 + z 1 ^ 2) * hs
  simp only [beta080_apply, KWActual070.rot070_zero, KWActual070.rot070_one,
    KWActual070.rot070_two, harg]

theorem beta080_sample : beta080 ![4/5, 0, 3/5] = 1 := by
  have e0 : (![(4:ℝ)/5, 0, 3/5] : SpatialPoint) 0 = 4 / 5 := rfl
  have e1 : (![(4:ℝ)/5, 0, 3/5] : SpatialPoint) 1 = 0 := rfl
  have e2 : (![(4:ℝ)/5, 0, 3/5] : SpatialPoint) 2 = 3 / 5 := rfl
  have hc : chi080 ((4 / 5 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 1 := by
    refine ContDiffBump.one_of_mem_closedBall chi080 ?_
    rw [Metric.mem_closedBall, Real.dist_eq, chi080_rIn,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4 / 5 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - 0)]
    norm_num
  have he : eta080 ((3 : ℝ) / 5) = 1 := by
    refine ContDiffBump.one_of_mem_closedBall eta080 ?_
    rw [Metric.mem_closedBall, Real.dist_eq, eta080_rIn,
      abs_of_nonpos (by norm_num : (3 : ℝ) / 5 - 1 ≤ 0)]
    norm_num
  rw [beta080_apply, e0, e1, e2, hc, he, one_mul]

theorem beta080_eq_zero_of_far (z : SpatialPoint)
    (h : z ∉ Metric.closedBall (0 : SpatialPoint) 2) : beta080 z = 0 := by
  have hz : ¬ ‖z‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  have hi3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hbig : ¬ (|z 0| ≤ 2 ∧ |z 1| ≤ 2 ∧ |z 2| ≤ 2) := by
    rintro ⟨a0, a1, a2⟩
    refine hz ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).2 ?_)
    intro i
    rw [Real.norm_eq_abs]
    rcases hi3 i with rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
  by_cases h2 : |z 2| ≤ 2
  · -- some horizontal coordinate exceeds 2, so the horizontal bump vanishes
    have hh : ¬ (|z 0| ≤ 2 ∧ |z 1| ≤ 2) := fun hk => hbig ⟨hk.1, hk.2, h2⟩
    have hq : (2:ℝ) ≤ z 0 ^ 2 + z 1 ^ 2 := by
      rcases not_and_or.mp hh with hk | hk
      · have : (2:ℝ) < |z 0| := lt_of_not_le hk
        nlinarith [sq_nonneg (z 1), sq_abs (z 0), abs_nonneg (z 0)]
      · have : (2:ℝ) < |z 1| := lt_of_not_le hk
        nlinarith [sq_nonneg (z 0), sq_abs (z 1), abs_nonneg (z 1)]
    rw [beta080_apply, chi080_eq_zero_of_le _ (by positivity) hq, zero_mul]
  · -- the height exceeds 2 in absolute value, so the height bump vanishes
    have h2' : (2:ℝ) < |z 2| := lt_of_not_le h2
    have hd : (3:ℝ) / 4 ≤ |z 2 - 1| := by
      rcases abs_cases (z 2 - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases abs_cases (z 2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          rw [e] <;> rw [e2] at h2' <;> linarith
    rw [beta080_apply, eta080_eq_zero_of_dist _ hd, mul_zero]

theorem beta080_height (z : SpatialPoint) (h : beta080 z ≠ 0) : 1 / 4 ≤ z 2 := by
  by_contra hc
  push_neg at hc
  refine h ?_
  have hd : (3:ℝ) / 4 ≤ |z 2 - 1| := by
    rcases abs_cases (z 2 - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  rw [beta080_apply, eta080_eq_zero_of_dist _ hd, mul_zero]

theorem beta080_nonneg (z : SpatialPoint) : 0 ≤ beta080 z := by
  rw [beta080_apply]
  exact mul_nonneg (ContDiffBump.nonneg chi080) (ContDiffBump.nonneg eta080)

end KWCut080

end
