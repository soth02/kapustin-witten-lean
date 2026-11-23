import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
open scoped BigOperators
set_option autoImplicit false
namespace Input3HRWeights

/-! The separable-majorant proof is reproduced from GmLatticeSummable246,
using Mathlib directly. This unit includes only the scalar weight. -/
-- A separable majorant, including the coordinate planes and the origin.
theorem one_dim_summable : Summable (fun k : ℤ => (1 + |(k : ℝ)|) ^ (-(5/3 : ℝ))) := by
  have h : Summable (fun k : ℕ => (1 + (k : ℝ)) ^ (-(5/3 : ℝ))) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (5/3)).2 (by norm_num)
    apply h.congr
    intro k
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ))]
    simp only [one_div, add_comm]
  apply Summable.of_nat_of_neg
  · apply h.congr
    intro k
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  · apply h.congr
    intro k
    simp only [Int.cast_neg, abs_neg, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]

theorem weight_summable :
    Summable (fun n : Fin 3 → ℤ => (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ)) := by
  let f : ℤ → ℝ := fun k => (1 + |(k : ℝ)|) ^ (-(5/3 : ℝ))
  have hf : Summable f := one_dim_summable
  have hf0 : ∀ k, 0 ≤ f k := fun k => Real.rpow_nonneg (by positivity) _
  have hp := hf.mul_of_nonneg (hf.mul_of_nonneg hf hf0 hf0) hf0
    (fun k => mul_nonneg (hf0 k.1) (hf0 k.2))
  have hinj : Function.Injective (fun n : Fin 3 → ℤ => (n 0, n 1, n 2)) := by
    intro n m h
    have h0 := congrArg (fun x : ℤ × ℤ × ℤ => x.1) h
    have h1 := congrArg (fun x : ℤ × ℤ × ℤ => x.2.1) h
    have h2 := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) h
    funext l
    fin_cases l <;> assumption
  have hs := hp.comp_injective hinj
  apply Summable.of_nonneg_of_le (fun (n : Fin 3 → ℤ) =>
    zpow_nonneg (show (0 : ℝ) ≤ 1 + ∑ l : Fin 3, |(n l : ℝ)| from
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)) _) (fun n => ?_) hs
  let w : ℝ := 1 + ∑ l : Fin 3, |(n l : ℝ)|
  have hw : 0 < w := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h (l : Fin 3) : w ^ (-(5/3 : ℝ)) ≤ f (n l) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · dsimp [w]
      exact add_le_add_left (Finset.single_le_sum (fun k _ => abs_nonneg ((n k : ℝ))) (Finset.mem_univ l)) 1
    · norm_num
  have hm := mul_le_mul (h 0) (mul_le_mul (h 1) (h 2)
    (Real.rpow_nonneg hw.le _) (hf0 _))
    (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg hw.le _)) (hf0 _)
  change w ^ (-5 : ℤ) ≤ f (n 0) * (f (n 1) * f (n 2))
  calc
    w ^ (-5 : ℤ) = w ^ (-(5/3 : ℝ)) * (w ^ (-(5/3 : ℝ)) * w ^ (-(5/3 : ℝ))) := by
      rw [← Real.rpow_intCast w (-5), ← Real.rpow_add hw, ← Real.rpow_add hw]
      norm_num
    _ ≤ _ := hm

end Input3HRWeights
