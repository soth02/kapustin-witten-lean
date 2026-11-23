import Coeff
import Lambda
import Scalar
set_option autoImplicit false
open scoped Matrix BigOperators
namespace IR307
theorem mem26_1 : (1 : Fin 48) ∉ ({26} : Finset (Fin 48)) := by decide

theorem sum48_two (f : Fin 48 → ℝ)
    (h : ∀ k, k ∉ ({1, 26} : Finset (Fin 48)) → f k = 0) :
    (∑ k, f k) = f 1 + f 26 := by
  have hs : (∑ k ∈ ({1, 26} : Finset (Fin 48)), f k) = ∑ k, f k :=
    Finset.sum_subset (Finset.subset_univ _) (by
      intro k _ hk
      exact h k hk)
  rw [← hs, Finset.sum_insert mem26_1, Finset.sum_singleton]

theorem mem_ten_1 : (1 : Fin 48) ∉ ({5, 10, 15, 20, 26, 28, 35, 36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_5 : (5 : Fin 48) ∉ ({10, 15, 20, 26, 28, 35, 36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_10 : (10 : Fin 48) ∉ ({15, 20, 26, 28, 35, 36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_15 : (15 : Fin 48) ∉ ({20, 26, 28, 35, 36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_20 : (20 : Fin 48) ∉ ({26, 28, 35, 36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_26 : (26 : Fin 48) ∉ ({28, 35, 36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_28 : (28 : Fin 48) ∉ ({35, 36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_35 : (35 : Fin 48) ∉ ({36, 43} : Finset (Fin 48)) := by decide
theorem mem_ten_36 : (36 : Fin 48) ∉ ({43} : Finset (Fin 48)) := by decide

theorem sum48_ten (f : Fin 48 → ℝ)
    (h : ∀ k, k ∉ ({1, 5, 10, 15, 20, 26, 28, 35, 36, 43} : Finset (Fin 48)) → f k = 0) :
    (∑ k, f k) = f 1 + f 5 + f 10 + f 15 + f 20 + f 26 + f 28 + f 35 + f 36 + f 43 := by
  have hs : (∑ k ∈ ({1, 5, 10, 15, 20, 26, 28, 35, 36, 43} : Finset (Fin 48)), f k) = ∑ k, f k :=
    Finset.sum_subset (Finset.subset_univ _) (by
      intro k _ hk
      exact h k hk)
  rw [← hs, Finset.sum_insert mem_ten_1, Finset.sum_insert mem_ten_5,
    Finset.sum_insert mem_ten_10, Finset.sum_insert mem_ten_15,
    Finset.sum_insert mem_ten_20, Finset.sum_insert mem_ten_26,
    Finset.sum_insert mem_ten_28, Finset.sum_insert mem_ten_35,
    Finset.sum_insert mem_ten_36, Finset.sum_singleton]
  ring
theorem aa_row26_support (z : ℝ) (k : Fin 48)
    (hk : k ∉ ({1, 5, 10, 15, 20, 26, 28, 35, 36, 43} : Finset (Fin 48))) : (aa z) 26 k = 0 := by
  fin_cases k
  · exact av_26_0 z
  · exact (hk (by decide)).elim
  · exact av_26_2 z
  · exact av_26_3 z
  · exact av_26_4 z
  · exact (hk (by decide)).elim
  · exact av_26_6 z
  · exact av_26_7 z
  · exact av_26_8 z
  · exact av_26_9 z
  · exact (hk (by decide)).elim
  · exact av_26_11 z
  · exact av_26_12 z
  · exact av_26_13 z
  · exact av_26_14 z
  · exact (hk (by decide)).elim
  · exact av_26_16 z
  · exact av_26_17 z
  · exact av_26_18 z
  · exact av_26_19 z
  · exact (hk (by decide)).elim
  · exact av_26_21 z
  · exact av_26_22 z
  · exact av_26_23 z
  · exact av_26_24 z
  · exact av_26_25 z
  · exact (hk (by decide)).elim
  · exact av_26_27 z
  · exact (hk (by decide)).elim
  · exact av_26_29 z
  · exact av_26_30 z
  · exact av_26_31 z
  · exact av_26_32 z
  · exact av_26_33 z
  · exact av_26_34 z
  · exact (hk (by decide)).elim
  · exact (hk (by decide)).elim
  · exact av_26_37 z
  · exact av_26_38 z
  · exact av_26_39 z
  · exact av_26_40 z
  · exact av_26_41 z
  · exact av_26_42 z
  · exact (hk (by decide)).elim
  · exact av_26_44 z
  · exact av_26_45 z
  · exact av_26_46 z
  · exact av_26_47 z
theorem lm_row26_support (k : Fin 48)
    (hk : k ∉ ({1, 26} : Finset (Fin 48))) : (lm) 26 k = 0 := by
  fin_cases k
  · exact lm_26_0
  · exact (hk (by decide)).elim
  · exact lm_26_2
  · exact lm_26_3
  · exact lm_26_4
  · exact lm_26_5
  · exact lm_26_6
  · exact lm_26_7
  · exact lm_26_8
  · exact lm_26_9
  · exact lm_26_10
  · exact lm_26_11
  · exact lm_26_12
  · exact lm_26_13
  · exact lm_26_14
  · exact lm_26_15
  · exact lm_26_16
  · exact lm_26_17
  · exact lm_26_18
  · exact lm_26_19
  · exact lm_26_20
  · exact lm_26_21
  · exact lm_26_22
  · exact lm_26_23
  · exact lm_26_24
  · exact lm_26_25
  · exact (hk (by decide)).elim
  · exact lm_26_27
  · exact lm_26_28
  · exact lm_26_29
  · exact lm_26_30
  · exact lm_26_31
  · exact lm_26_32
  · exact lm_26_33
  · exact lm_26_34
  · exact lm_26_35
  · exact lm_26_36
  · exact lm_26_37
  · exact lm_26_38
  · exact lm_26_39
  · exact lm_26_40
  · exact lm_26_41
  · exact lm_26_42
  · exact lm_26_43
  · exact lm_26_44
  · exact lm_26_45
  · exact lm_26_46
  · exact lm_26_47
theorem product_la (z : ℝ) (j : Fin 48) :
    (lm * aa z) 26 j = (lm) 26 1 * (aa z) 1 j + (lm) 26 26 * (aa z) 26 j := by
  rw [Matrix.mul_apply]
  apply sum48_two
  intro k hk
  rw [lm_row26_support k hk]
  exact zero_mul _
theorem product_al (z : ℝ) (j : Fin 48) :
    (aa z * lm) 26 j = (aa z) 26 1 * (lm) 1 j + (aa z) 26 5 * (lm) 5 j + (aa z) 26 10 * (lm) 10 j + (aa z) 26 15 * (lm) 15 j + (aa z) 26 20 * (lm) 20 j + (aa z) 26 26 * (lm) 26 j + (aa z) 26 28 * (lm) 28 j + (aa z) 26 35 * (lm) 35 j + (aa z) 26 36 * (lm) 36 j + (aa z) 26 43 * (lm) 43 j := by
  rw [Matrix.mul_apply]
  apply sum48_ten
  intro k hk
  rw [aa_row26_support z k hk]
  exact zero_mul _
theorem product_a2 (z : ℝ) (j : Fin 48) :
    (aa z * aa z) 26 j = (aa z) 26 1 * (aa z) 1 j + (aa z) 26 5 * (aa z) 5 j + (aa z) 26 10 * (aa z) 10 j + (aa z) 26 15 * (aa z) 15 j + (aa z) 26 20 * (aa z) 20 j + (aa z) 26 26 * (aa z) 26 j + (aa z) 26 28 * (aa z) 28 j + (aa z) 26 35 * (aa z) 35 j + (aa z) 26 36 * (aa z) 36 j + (aa z) 26 43 * (aa z) 43 j := by
  rw [Matrix.mul_apply]
  apply sum48_ten
  intro k hk
  rw [aa_row26_support z k hk]
  exact zero_mul _
theorem bind_a1_1 (z : ℝ) : aa z 1 1 = IRScalar307.a1_1 z := by
  exact av_1_1 z
theorem bind_a1_5 (z : ℝ) : aa z 1 5 = IRScalar307.a1_5 z := by
  exact av_1_5 z
theorem bind_a1_10 (z : ℝ) : aa z 1 10 = IRScalar307.a1_10 z := by
  exact av_1_10 z
theorem bind_a1_15 (z : ℝ) : aa z 1 15 = IRScalar307.a1_15 z := by
  exact av_1_15 z
theorem bind_a1_20 (z : ℝ) : aa z 1 20 = IRScalar307.a1_20 z := by
  exact av_1_20 z
theorem bind_a5_1 (z : ℝ) : aa z 5 1 = IRScalar307.a5_1 z := by
  exact av_5_1 z
theorem bind_a5_5 (z : ℝ) : aa z 5 5 = IRScalar307.a5_5 z := by
  exact av_5_5 z
theorem bind_a5_10 (z : ℝ) : aa z 5 10 = IRScalar307.a5_10 z := by
  exact av_5_10 z
theorem bind_a5_15 (z : ℝ) : aa z 5 15 = IRScalar307.a5_15 z := by
  exact av_5_15 z
theorem bind_a5_20 (z : ℝ) : aa z 5 20 = IRScalar307.a5_20 z := by
  exact av_5_20 z
theorem bind_a10_1 (z : ℝ) : aa z 10 1 = IRScalar307.a10_1 z := by
  exact av_10_1 z
theorem bind_a10_5 (z : ℝ) : aa z 10 5 = IRScalar307.a10_5 z := by
  exact av_10_5 z
theorem bind_a10_10 (z : ℝ) : aa z 10 10 = IRScalar307.a10_10 z := by
  exact av_10_10 z
theorem bind_a10_15 (z : ℝ) : aa z 10 15 = IRScalar307.a10_15 z := by
  exact av_10_15 z
theorem bind_a10_20 (z : ℝ) : aa z 10 20 = IRScalar307.a10_20 z := by
  exact av_10_20 z
theorem bind_a15_1 (z : ℝ) : aa z 15 1 = IRScalar307.a15_1 z := by
  exact av_15_1 z
theorem bind_a15_5 (z : ℝ) : aa z 15 5 = IRScalar307.a15_5 z := by
  exact av_15_5 z
theorem bind_a15_10 (z : ℝ) : aa z 15 10 = IRScalar307.a15_10 z := by
  exact av_15_10 z
theorem bind_a15_15 (z : ℝ) : aa z 15 15 = IRScalar307.a15_15 z := by
  exact av_15_15 z
theorem bind_a15_20 (z : ℝ) : aa z 15 20 = IRScalar307.a15_20 z := by
  exact av_15_20 z
theorem bind_a20_1 (z : ℝ) : aa z 20 1 = IRScalar307.a20_1 z := by
  exact av_20_1 z
theorem bind_a20_5 (z : ℝ) : aa z 20 5 = IRScalar307.a20_5 z := by
  exact av_20_5 z
theorem bind_a20_10 (z : ℝ) : aa z 20 10 = IRScalar307.a20_10 z := by
  exact av_20_10 z
theorem bind_a20_15 (z : ℝ) : aa z 20 15 = IRScalar307.a20_15 z := by
  exact av_20_15 z
theorem bind_a20_20 (z : ℝ) : aa z 20 20 = IRScalar307.a20_20 z := by
  exact av_20_20 z
theorem bind_a26_1 (z : ℝ) : aa z 26 1 = IRScalar307.a26_1 z := by
  exact av_26_1 z
theorem bind_a26_5 (z : ℝ) : aa z 26 5 = IRScalar307.a26_5 z := by
  exact av_26_5 z
theorem bind_a26_10 (z : ℝ) : aa z 26 10 = IRScalar307.a26_10 z := by
  exact av_26_10 z
theorem bind_a26_15 (z : ℝ) : aa z 26 15 = IRScalar307.a26_15 z := by
  exact av_26_15 z
theorem bind_a26_20 (z : ℝ) : aa z 26 20 = IRScalar307.a26_20 z := by
  exact av_26_20 z
theorem bind_a26_26 (z : ℝ) : aa z 26 26 = IRScalar307.a26_26 z := by
  exact av_26_26 z
theorem bind_a26_28 (z : ℝ) : aa z 26 28 = IRScalar307.a26_28 z := by
  exact av_26_28 z
theorem bind_a26_35 (z : ℝ) : aa z 26 35 = IRScalar307.a26_35 z := by
  exact av_26_35 z
theorem bind_a26_36 (z : ℝ) : aa z 26 36 = IRScalar307.a26_36 z := by
  exact av_26_36 z
theorem bind_a26_43 (z : ℝ) : aa z 26 43 = IRScalar307.a26_43 z := by
  exact av_26_43 z
theorem bind_a28_1 (z : ℝ) : aa z 28 1 = IRScalar307.a28_1 z := by
  exact av_28_1 z
theorem bind_a28_5 (z : ℝ) : aa z 28 5 = IRScalar307.a28_5 z := by
  exact av_28_5 z
theorem bind_a28_10 (z : ℝ) : aa z 28 10 = IRScalar307.a28_10 z := by
  exact av_28_10 z
theorem bind_a28_15 (z : ℝ) : aa z 28 15 = IRScalar307.a28_15 z := by
  exact av_28_15 z
theorem bind_a28_20 (z : ℝ) : aa z 28 20 = IRScalar307.a28_20 z := by
  exact av_28_20 z
theorem bind_a35_1 (z : ℝ) : aa z 35 1 = IRScalar307.a35_1 z := by
  exact av_35_1 z
theorem bind_a35_5 (z : ℝ) : aa z 35 5 = IRScalar307.a35_5 z := by
  exact av_35_5 z
theorem bind_a35_10 (z : ℝ) : aa z 35 10 = IRScalar307.a35_10 z := by
  exact av_35_10 z
theorem bind_a35_15 (z : ℝ) : aa z 35 15 = IRScalar307.a35_15 z := by
  exact av_35_15 z
theorem bind_a35_20 (z : ℝ) : aa z 35 20 = IRScalar307.a35_20 z := by
  exact av_35_20 z
theorem bind_a36_1 (z : ℝ) : aa z 36 1 = IRScalar307.a36_1 z := by
  exact av_36_1 z
theorem bind_a36_5 (z : ℝ) : aa z 36 5 = IRScalar307.a36_5 z := by
  exact av_36_5 z
theorem bind_a36_10 (z : ℝ) : aa z 36 10 = IRScalar307.a36_10 z := by
  exact av_36_10 z
theorem bind_a36_15 (z : ℝ) : aa z 36 15 = IRScalar307.a36_15 z := by
  exact av_36_15 z
theorem bind_a36_20 (z : ℝ) : aa z 36 20 = IRScalar307.a36_20 z := by
  exact av_36_20 z
theorem bind_a43_1 (z : ℝ) : aa z 43 1 = IRScalar307.a43_1 z := by
  exact av_43_1 z
theorem bind_a43_5 (z : ℝ) : aa z 43 5 = IRScalar307.a43_5 z := by
  exact av_43_5 z
theorem bind_a43_10 (z : ℝ) : aa z 43 10 = IRScalar307.a43_10 z := by
  exact av_43_10 z
theorem bind_a43_15 (z : ℝ) : aa z 43 15 = IRScalar307.a43_15 z := by
  exact av_43_15 z
theorem bind_a43_20 (z : ℝ) : aa z 43 20 = IRScalar307.a43_20 z := by
  exact av_43_20 z
theorem bind_b26_1 (z : ℝ) : bb z 26 1 = IRScalar307.b26_1 z := by
  exact bv_26_1 z
theorem bind_b26_5 (z : ℝ) : bb z 26 5 = IRScalar307.b26_5 z := by
  exact bv_26_5 z
theorem bind_b26_10 (z : ℝ) : bb z 26 10 = IRScalar307.b26_10 z := by
  exact bv_26_10 z
theorem bind_b26_15 (z : ℝ) : bb z 26 15 = IRScalar307.b26_15 z := by
  exact bv_26_15 z
theorem bind_b26_20 (z : ℝ) : bb z 26 20 = IRScalar307.b26_20 z := by
  exact bv_26_20 z
end IR307
