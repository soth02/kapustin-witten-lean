import GmOffDiagOverlap159
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false

/-!
# Vertical branch of Hcand (planner unit gm/256/U252V)

(a) Under a summable norm majorant the divided sixth-difference series equals the plain
lattice Fourier series wherever the phase `dj i r` is nonzero (from the accepted
`GmOffDiagOverlap159.iter_step159`, gm-sixthdiff-1217-21d501).
(b) The exponential weight `exp(-κ Σ_l |n_l|)` is summable over `ℤ^3` for `κ > 0`.
The two theorem statements are the frozen planner skeleton, unchanged.
-/

namespace GmVertical252

theorem vertical_patch252 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (b : (Fin 3 → ℤ) → E) (v : (Fin 3 → ℤ) → ℝ)
    (hv : Summable v) (hb : ∀ n : Fin 3 → ℤ, ‖b n‖ ≤ v n)
    (i : Fin 3) (r : Fin 3 → ℝ) (hr : dj i r ≠ 0) :
    (dj i r ^ 6)⁻¹ • F216 (Nat.iterate (diff i) 6 b) r = F216 b r := by
  have hs : Summable (fun n => ephase r n • b n) := by
    refine Summable.of_norm_bounded v hv (fun n => ?_)
    have h1 : ‖ephase r n‖ = 1 := by
      simp only [ephase]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_smul, h1, one_mul]
    exact hb n
  rw [(iter_step159 i r 6 b hs).2]
  exact inv_smul_smul₀ (pow_ne_zero 6 hr) _

theorem exp_weight_summable252 (κ : ℝ) (hκ : 0 < κ) :
    Summable (fun n : Fin 3 → ℤ => Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|)) := by
  -- ratio of the one-dimensional geometric series
  have hq0 : 0 ≤ Real.exp (-κ) := (Real.exp_pos _).le
  have hq1 : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)
  have hgeo : Summable (fun k : ℕ => Real.exp (-κ) ^ k) :=
    summable_geometric_of_lt_one hq0 hq1
  -- one coordinate: `m ↦ exp(-κ |m|)` over `ℤ`
  have hnat : (fun k : ℕ => Real.exp (-κ * |(((k : ℤ)) : ℝ)|)) =
      (fun k : ℕ => Real.exp (-κ) ^ k) := by
    funext k
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k), ← Real.exp_nat_mul, mul_comm]
  have hneg : (fun k : ℕ => Real.exp (-κ * |(Int.cast (-(k : ℤ)) : ℝ)|)) =
      (fun k : ℕ => Real.exp (-κ) ^ k) := by
    funext k
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg k),
      ← Real.exp_nat_mul, mul_comm]
  have hg : Summable (fun m : ℤ => Real.exp (-κ * |(m : ℝ)|)) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · rw [hnat]; exact hgeo
    · rw [hneg]; exact hgeo
  have hg0 : 0 ≤ (fun m : ℤ => Real.exp (-κ * |(m : ℝ)|)) := by
    intro m
    exact (Real.exp_pos _).le
  -- product family over `ℤ × (ℤ × ℤ)`
  have h23 : Summable (fun x : ℤ × ℤ =>
      Real.exp (-κ * |(x.1 : ℝ)|) * Real.exp (-κ * |(x.2 : ℝ)|)) :=
    Summable.mul_of_nonneg (f := fun m : ℤ => Real.exp (-κ * |(m : ℝ)|))
      (g := fun m : ℤ => Real.exp (-κ * |(m : ℝ)|)) hg hg hg0 hg0
  have h23_0 : 0 ≤ (fun x : ℤ × ℤ =>
      Real.exp (-κ * |(x.1 : ℝ)|) * Real.exp (-κ * |(x.2 : ℝ)|)) := by
    intro x
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h3 : Summable (fun x : ℤ × (ℤ × ℤ) =>
      Real.exp (-κ * |(x.1 : ℝ)|) *
        (Real.exp (-κ * |(x.2.1 : ℝ)|) * Real.exp (-κ * |(x.2.2 : ℝ)|))) :=
    Summable.mul_of_nonneg (f := fun m : ℤ => Real.exp (-κ * |(m : ℝ)|))
      (g := fun x : ℤ × ℤ =>
        Real.exp (-κ * |(x.1 : ℝ)|) * Real.exp (-κ * |(x.2 : ℝ)|)) hg h23 hg0 h23_0
  -- pull back along the injective map `n ↦ (n 0, (n 1, n 2))`
  have he : Function.Injective (fun n : Fin 3 → ℤ => (n 0, (n 1, n 2))) := by
    intro n m h
    simp only [Prod.mk.injEq] at h
    funext l
    fin_cases l
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (h3.comp_injective he).congr (fun n => ?_)
  simp only [Function.comp, Fin.sum_univ_three, mul_add, Real.exp_add, mul_assoc]

end GmVertical252
