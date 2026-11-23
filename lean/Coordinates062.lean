/-
Packet 062 (parent): both inverse identities of the coordinate maps, slot by slot from the
literal column table, then assembled over all 48 slots.  A nonzero Gram diagonal alone is not
used as a surjectivity argument: each composite is computed literally.
-/
import MatrixData062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWMatrix062

open KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053



/-- Function extensionality on `Fin 48` from the 48 literal slot equalities (fast: `assumption`). -/
theorem fin48_funext062 {f g : Fin 48 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7) (h8 : f 8 = g 8) (h9 : f 9 = g 9) (h10 : f 10 = g 10) (h11 : f 11 = g 11) (h12 : f 12 = g 12) (h13 : f 13 = g 13) (h14 : f 14 = g 14) (h15 : f 15 = g 15) (h16 : f 16 = g 16) (h17 : f 17 = g 17) (h18 : f 18 = g 18) (h19 : f 19 = g 19) (h20 : f 20 = g 20) (h21 : f 21 = g 21) (h22 : f 22 = g 22) (h23 : f 23 = g 23) (h24 : f 24 = g 24) (h25 : f 25 = g 25) (h26 : f 26 = g 26) (h27 : f 27 = g 27) (h28 : f 28 = g 28) (h29 : f 29 = g 29) (h30 : f 30 = g 30) (h31 : f 31 = g 31) (h32 : f 32 = g 32) (h33 : f 33 = g 33) (h34 : f 34 = g 34) (h35 : f 35 = g 35) (h36 : f 36 = g 36) (h37 : f 37 = g 37) (h38 : f 38 = g 38) (h39 : f 39 = g 39) (h40 : f 40 = g 40) (h41 : f 41 = g 41) (h42 : f 42 = g 42) (h43 : f 43 = g 43) (h44 : f 44 = g 44) (h45 : f 45 = g 45) (h46 : f 46 = g 46) (h47 : f 47 = g 47) : f = g := by
  funext j
  fin_cases j <;> assumption

/-- A predicate on `Fin 48` from its 48 literal instances (fast: `assumption`). -/
theorem fin48_forall062 {P : Fin 48 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39) (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem coordOrig062_0 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 0 = y 0 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_0, gram062_0]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_0]
  ring
theorem coordOrig062_1 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 1 = y 1 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_1, gram062_1]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_21]
  ring
theorem coordOrig062_2 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 2 = y 2 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_2, gram062_2]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_3]
  ring
theorem coordOrig062_3 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 3 = y 3 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_3, gram062_3]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_9]
  ring
theorem coordOrig062_4 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 4 = y 4 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_4, gram062_4]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_6]
  ring
theorem coordOrig062_5 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 5 = y 5 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_5, gram062_5]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_12]
  ring
theorem coordOrig062_6 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 6 = y 6 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_6, gram062_6]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_18]
  ring
theorem coordOrig062_7 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 7 = y 7 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_7, gram062_7]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_15]
  ring
theorem coordOrig062_8 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 8 = y 8 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_8, gram062_8]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_1, toOriginal062_slot_23]
  ring
theorem coordOrig062_9 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 9 = y 9 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_9, gram062_9]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_1, toOriginal062_slot_23]
  ring
theorem coordOrig062_10 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 10 = y 10 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_10, gram062_10]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_2, toOriginal062_slot_22]
  ring
theorem coordOrig062_11 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 11 = y 11 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_11, gram062_11]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_2, toOriginal062_slot_22]
  ring
theorem coordOrig062_12 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 12 = y 12 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_12, gram062_12]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_17, toOriginal062_slot_19]
  ring
theorem coordOrig062_13 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 13 = y 13 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_13, gram062_13]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_17, toOriginal062_slot_19]
  ring
theorem coordOrig062_14 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 14 = y 14 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_14, gram062_14]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_16, toOriginal062_slot_20]
  ring
theorem coordOrig062_15 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 15 = y 15 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_15, gram062_15]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_16, toOriginal062_slot_20]
  ring
theorem coordOrig062_16 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 16 = y 16 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_16, gram062_16]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_4, toOriginal062_slot_8]
  ring
theorem coordOrig062_17 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 17 = y 17 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_17, gram062_17]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_4, toOriginal062_slot_8]
  ring
theorem coordOrig062_18 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 18 = y 18 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_18, gram062_18]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_10, toOriginal062_slot_14]
  ring
theorem coordOrig062_19 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 19 = y 19 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_19, gram062_19]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_10, toOriginal062_slot_14]
  ring
theorem coordOrig062_20 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 20 = y 20 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_20, gram062_20]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_5, toOriginal062_slot_7]
  ring
theorem coordOrig062_21 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 21 = y 21 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_21, gram062_21]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_5, toOriginal062_slot_7]
  ring
theorem coordOrig062_22 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 22 = y 22 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_22, gram062_22]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_11, toOriginal062_slot_13]
  ring
theorem coordOrig062_23 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 23 = y 23 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_23, gram062_23]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_11, toOriginal062_slot_13]
  ring
theorem coordOrig062_24 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 24 = y 24 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_24, gram062_24]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_24]
  ring
theorem coordOrig062_25 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 25 = y 25 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_25, gram062_25]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_45]
  ring
theorem coordOrig062_26 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 26 = y 26 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_26, gram062_26]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_27]
  ring
theorem coordOrig062_27 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 27 = y 27 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_27, gram062_27]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_33]
  ring
theorem coordOrig062_28 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 28 = y 28 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_28, gram062_28]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_30]
  ring
theorem coordOrig062_29 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 29 = y 29 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_29, gram062_29]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_36]
  ring
theorem coordOrig062_30 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 30 = y 30 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_30, gram062_30]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_42]
  ring
theorem coordOrig062_31 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 31 = y 31 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_31, gram062_31]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_39]
  ring
theorem coordOrig062_32 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 32 = y 32 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_32, gram062_32]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_25, toOriginal062_slot_47]
  ring
theorem coordOrig062_33 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 33 = y 33 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_33, gram062_33]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_25, toOriginal062_slot_47]
  ring
theorem coordOrig062_34 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 34 = y 34 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_34, gram062_34]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_26, toOriginal062_slot_46]
  ring
theorem coordOrig062_35 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 35 = y 35 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_35, gram062_35]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_26, toOriginal062_slot_46]
  ring
theorem coordOrig062_36 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 36 = y 36 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_36, gram062_36]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_41, toOriginal062_slot_43]
  ring
theorem coordOrig062_37 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 37 = y 37 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_37, gram062_37]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_41, toOriginal062_slot_43]
  ring
theorem coordOrig062_38 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 38 = y 38 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_38, gram062_38]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_40, toOriginal062_slot_44]
  ring
theorem coordOrig062_39 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 39 = y 39 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_39, gram062_39]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_40, toOriginal062_slot_44]
  ring
theorem coordOrig062_40 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 40 = y 40 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_40, gram062_40]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_28, toOriginal062_slot_32]
  ring
theorem coordOrig062_41 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 41 = y 41 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_41, gram062_41]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_28, toOriginal062_slot_32]
  ring
theorem coordOrig062_42 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 42 = y 42 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_42, gram062_42]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_34, toOriginal062_slot_38]
  ring
theorem coordOrig062_43 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 43 = y 43 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_43, gram062_43]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_34, toOriginal062_slot_38]
  ring
theorem coordOrig062_44 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 44 = y 44 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_44, gram062_44]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_29, toOriginal062_slot_31]
  ring
theorem coordOrig062_45 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 45 = y 45 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_45, gram062_45]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_29, toOriginal062_slot_31]
  ring
theorem coordOrig062_46 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 46 = y 46 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_46, gram062_46]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_35, toOriginal062_slot_37]
  ring
theorem coordOrig062_47 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) 47 = y 47 := by
  simp only [toCoordinates062, sum_univ_48_057, column062_47, gram062_47]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  simp only [toOriginal062_slot_35, toOriginal062_slot_37]
  ring
theorem origCoord062_0 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 0 = x 0 := by
  simp only [toOriginal062_slot_0]
  simp only [toCoordinates062, sum_univ_48_057, column062_0, gram062_0]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_1 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 1 = x 1 := by
  simp only [toOriginal062_slot_1]
  simp only [toCoordinates062, sum_univ_48_057, column062_8, gram062_8, column062_9, gram062_9]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_2 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 2 = x 2 := by
  simp only [toOriginal062_slot_2]
  simp only [toCoordinates062, sum_univ_48_057, column062_10, gram062_10, column062_11, gram062_11]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_3 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 3 = x 3 := by
  simp only [toOriginal062_slot_3]
  simp only [toCoordinates062, sum_univ_48_057, column062_2, gram062_2]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_4 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 4 = x 4 := by
  simp only [toOriginal062_slot_4]
  simp only [toCoordinates062, sum_univ_48_057, column062_16, gram062_16, column062_17, gram062_17]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_5 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 5 = x 5 := by
  simp only [toOriginal062_slot_5]
  simp only [toCoordinates062, sum_univ_48_057, column062_20, gram062_20, column062_21, gram062_21]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_6 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 6 = x 6 := by
  simp only [toOriginal062_slot_6]
  simp only [toCoordinates062, sum_univ_48_057, column062_4, gram062_4]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_7 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 7 = x 7 := by
  simp only [toOriginal062_slot_7]
  simp only [toCoordinates062, sum_univ_48_057, column062_20, gram062_20, column062_21, gram062_21]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_8 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 8 = x 8 := by
  simp only [toOriginal062_slot_8]
  simp only [toCoordinates062, sum_univ_48_057, column062_16, gram062_16, column062_17, gram062_17]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_9 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 9 = x 9 := by
  simp only [toOriginal062_slot_9]
  simp only [toCoordinates062, sum_univ_48_057, column062_3, gram062_3]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_10 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 10 = x 10 := by
  simp only [toOriginal062_slot_10]
  simp only [toCoordinates062, sum_univ_48_057, column062_18, gram062_18, column062_19, gram062_19]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_11 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 11 = x 11 := by
  simp only [toOriginal062_slot_11]
  simp only [toCoordinates062, sum_univ_48_057, column062_22, gram062_22, column062_23, gram062_23]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_12 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 12 = x 12 := by
  simp only [toOriginal062_slot_12]
  simp only [toCoordinates062, sum_univ_48_057, column062_5, gram062_5]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_13 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 13 = x 13 := by
  simp only [toOriginal062_slot_13]
  simp only [toCoordinates062, sum_univ_48_057, column062_22, gram062_22, column062_23, gram062_23]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_14 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 14 = x 14 := by
  simp only [toOriginal062_slot_14]
  simp only [toCoordinates062, sum_univ_48_057, column062_18, gram062_18, column062_19, gram062_19]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_15 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 15 = x 15 := by
  simp only [toOriginal062_slot_15]
  simp only [toCoordinates062, sum_univ_48_057, column062_7, gram062_7]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_16 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 16 = x 16 := by
  simp only [toOriginal062_slot_16]
  simp only [toCoordinates062, sum_univ_48_057, column062_14, gram062_14, column062_15, gram062_15]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_17 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 17 = x 17 := by
  simp only [toOriginal062_slot_17]
  simp only [toCoordinates062, sum_univ_48_057, column062_12, gram062_12, column062_13, gram062_13]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_18 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 18 = x 18 := by
  simp only [toOriginal062_slot_18]
  simp only [toCoordinates062, sum_univ_48_057, column062_6, gram062_6]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_19 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 19 = x 19 := by
  simp only [toOriginal062_slot_19]
  simp only [toCoordinates062, sum_univ_48_057, column062_12, gram062_12, column062_13, gram062_13]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_20 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 20 = x 20 := by
  simp only [toOriginal062_slot_20]
  simp only [toCoordinates062, sum_univ_48_057, column062_14, gram062_14, column062_15, gram062_15]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_21 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 21 = x 21 := by
  simp only [toOriginal062_slot_21]
  simp only [toCoordinates062, sum_univ_48_057, column062_1, gram062_1]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_22 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 22 = x 22 := by
  simp only [toOriginal062_slot_22]
  simp only [toCoordinates062, sum_univ_48_057, column062_10, gram062_10, column062_11, gram062_11]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_23 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 23 = x 23 := by
  simp only [toOriginal062_slot_23]
  simp only [toCoordinates062, sum_univ_48_057, column062_8, gram062_8, column062_9, gram062_9]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_24 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 24 = x 24 := by
  simp only [toOriginal062_slot_24]
  simp only [toCoordinates062, sum_univ_48_057, column062_24, gram062_24]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_25 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 25 = x 25 := by
  simp only [toOriginal062_slot_25]
  simp only [toCoordinates062, sum_univ_48_057, column062_32, gram062_32, column062_33, gram062_33]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_26 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 26 = x 26 := by
  simp only [toOriginal062_slot_26]
  simp only [toCoordinates062, sum_univ_48_057, column062_34, gram062_34, column062_35, gram062_35]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_27 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 27 = x 27 := by
  simp only [toOriginal062_slot_27]
  simp only [toCoordinates062, sum_univ_48_057, column062_26, gram062_26]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_28 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 28 = x 28 := by
  simp only [toOriginal062_slot_28]
  simp only [toCoordinates062, sum_univ_48_057, column062_40, gram062_40, column062_41, gram062_41]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_29 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 29 = x 29 := by
  simp only [toOriginal062_slot_29]
  simp only [toCoordinates062, sum_univ_48_057, column062_44, gram062_44, column062_45, gram062_45]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_30 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 30 = x 30 := by
  simp only [toOriginal062_slot_30]
  simp only [toCoordinates062, sum_univ_48_057, column062_28, gram062_28]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_31 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 31 = x 31 := by
  simp only [toOriginal062_slot_31]
  simp only [toCoordinates062, sum_univ_48_057, column062_44, gram062_44, column062_45, gram062_45]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_32 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 32 = x 32 := by
  simp only [toOriginal062_slot_32]
  simp only [toCoordinates062, sum_univ_48_057, column062_40, gram062_40, column062_41, gram062_41]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_33 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 33 = x 33 := by
  simp only [toOriginal062_slot_33]
  simp only [toCoordinates062, sum_univ_48_057, column062_27, gram062_27]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_34 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 34 = x 34 := by
  simp only [toOriginal062_slot_34]
  simp only [toCoordinates062, sum_univ_48_057, column062_42, gram062_42, column062_43, gram062_43]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_35 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 35 = x 35 := by
  simp only [toOriginal062_slot_35]
  simp only [toCoordinates062, sum_univ_48_057, column062_46, gram062_46, column062_47, gram062_47]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_36 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 36 = x 36 := by
  simp only [toOriginal062_slot_36]
  simp only [toCoordinates062, sum_univ_48_057, column062_29, gram062_29]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_37 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 37 = x 37 := by
  simp only [toOriginal062_slot_37]
  simp only [toCoordinates062, sum_univ_48_057, column062_46, gram062_46, column062_47, gram062_47]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_38 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 38 = x 38 := by
  simp only [toOriginal062_slot_38]
  simp only [toCoordinates062, sum_univ_48_057, column062_42, gram062_42, column062_43, gram062_43]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_39 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 39 = x 39 := by
  simp only [toOriginal062_slot_39]
  simp only [toCoordinates062, sum_univ_48_057, column062_31, gram062_31]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_40 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 40 = x 40 := by
  simp only [toOriginal062_slot_40]
  simp only [toCoordinates062, sum_univ_48_057, column062_38, gram062_38, column062_39, gram062_39]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_41 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 41 = x 41 := by
  simp only [toOriginal062_slot_41]
  simp only [toCoordinates062, sum_univ_48_057, column062_36, gram062_36, column062_37, gram062_37]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_42 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 42 = x 42 := by
  simp only [toOriginal062_slot_42]
  simp only [toCoordinates062, sum_univ_48_057, column062_30, gram062_30]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_43 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 43 = x 43 := by
  simp only [toOriginal062_slot_43]
  simp only [toCoordinates062, sum_univ_48_057, column062_36, gram062_36, column062_37, gram062_37]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_44 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 44 = x 44 := by
  simp only [toOriginal062_slot_44]
  simp only [toCoordinates062, sum_univ_48_057, column062_38, gram062_38, column062_39, gram062_39]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_45 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 45 = x 45 := by
  simp only [toOriginal062_slot_45]
  simp only [toCoordinates062, sum_univ_48_057, column062_25, gram062_25]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_46 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 46 = x 46 := by
  simp only [toOriginal062_slot_46]
  simp only [toCoordinates062, sum_univ_48_057, column062_34, gram062_34, column062_35, gram062_35]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring
theorem origCoord062_47 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) 47 = x 47 := by
  simp only [toOriginal062_slot_47]
  simp only [toCoordinates062, sum_univ_48_057, column062_32, gram062_32, column062_33, gram062_33]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, sub_eq_add_neg]
  ring

/-- Left inverse: `toCoordinates062 ∘ toOriginal062 = id`. -/
theorem toCoordinates_toOriginal062 (y : Fin 48 → ℝ) : toCoordinates062 (toOriginal062 y) = y :=
  fin48_funext062 (f := toCoordinates062 (toOriginal062 y)) (g := y) (coordOrig062_0 y) (coordOrig062_1 y) (coordOrig062_2 y) (coordOrig062_3 y) (coordOrig062_4 y) (coordOrig062_5 y) (coordOrig062_6 y) (coordOrig062_7 y) (coordOrig062_8 y) (coordOrig062_9 y) (coordOrig062_10 y) (coordOrig062_11 y) (coordOrig062_12 y) (coordOrig062_13 y) (coordOrig062_14 y) (coordOrig062_15 y) (coordOrig062_16 y) (coordOrig062_17 y) (coordOrig062_18 y) (coordOrig062_19 y) (coordOrig062_20 y) (coordOrig062_21 y) (coordOrig062_22 y) (coordOrig062_23 y) (coordOrig062_24 y) (coordOrig062_25 y) (coordOrig062_26 y) (coordOrig062_27 y) (coordOrig062_28 y) (coordOrig062_29 y) (coordOrig062_30 y) (coordOrig062_31 y) (coordOrig062_32 y) (coordOrig062_33 y) (coordOrig062_34 y) (coordOrig062_35 y) (coordOrig062_36 y) (coordOrig062_37 y) (coordOrig062_38 y) (coordOrig062_39 y) (coordOrig062_40 y) (coordOrig062_41 y) (coordOrig062_42 y) (coordOrig062_43 y) (coordOrig062_44 y) (coordOrig062_45 y) (coordOrig062_46 y) (coordOrig062_47 y)

/-- Right inverse: `toOriginal062 ∘ toCoordinates062 = id`. -/
theorem toOriginal_toCoordinates062 (x : Fin 48 → ℝ) : toOriginal062 (toCoordinates062 x) = x :=
  fin48_funext062 (f := toOriginal062 (toCoordinates062 x)) (g := x) (origCoord062_0 x) (origCoord062_1 x) (origCoord062_2 x) (origCoord062_3 x) (origCoord062_4 x) (origCoord062_5 x) (origCoord062_6 x) (origCoord062_7 x) (origCoord062_8 x) (origCoord062_9 x) (origCoord062_10 x) (origCoord062_11 x) (origCoord062_12 x) (origCoord062_13 x) (origCoord062_14 x) (origCoord062_15 x) (origCoord062_16 x) (origCoord062_17 x) (origCoord062_18 x) (origCoord062_19 x) (origCoord062_20 x) (origCoord062_21 x) (origCoord062_22 x) (origCoord062_23 x) (origCoord062_24 x) (origCoord062_25 x) (origCoord062_26 x) (origCoord062_27 x) (origCoord062_28 x) (origCoord062_29 x) (origCoord062_30 x) (origCoord062_31 x) (origCoord062_32 x) (origCoord062_33 x) (origCoord062_34 x) (origCoord062_35 x) (origCoord062_36 x) (origCoord062_37 x) (origCoord062_38 x) (origCoord062_39 x) (origCoord062_40 x) (origCoord062_41 x) (origCoord062_42 x) (origCoord062_43 x) (origCoord062_44 x) (origCoord062_45 x) (origCoord062_46 x) (origCoord062_47 x)

end KWMatrix062
