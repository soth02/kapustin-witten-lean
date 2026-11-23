import D11Lookup657
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657
noncomputable def CjOf (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (i j : Fin 48) : ℝ :=
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    ((((((R g).getD l.val []).getD ((idx g).idxOf i.val) []).getD ((idx g).idxOf j.val) 0) : ℚ) : ℝ) else 0
noncomputable def ceOf (R : Fin 8 → List (List (List ℚ))) (g p q : ℕ) (l : Fin 8) : ℝ :=
  (((((R ⟨g % 8, Nat.mod_lt _ (by decide)⟩).getD l.val []).getD p []).getD q 0 : ℚ) : ℝ)
noncomputable def ce (g p q : ℕ) (l : Fin 8) : ℝ := (((((raw ⟨g % 8, Nat.mod_lt _ (by decide)⟩).getD l.val []).getD p []).getD q 0 : ℚ) : ℝ)
noncomputable def ae (z : ℝ) (g p q : ℕ) : ℝ := ∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) * ce g p q l
noncomputable def be (z : ℝ) (g p q : ℕ) : ℝ := ∑ l : Fin 8, (2 * (l.val : ℝ) * e z ^ (l.val-1) * d z ^ (8-l.val)) * ce g p q l
theorem cjGroup_1 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 1 j = if j.val ∈ idx 1 then ceOf R 1 0 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_1 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 1 j = (if j = 1 then ceOf R 1 0 0 l else 0) + (if j = 5 then ceOf R 1 0 1 l else 0) + (if j = 10 then ceOf R 1 0 2 l else 0) + (if j = 15 then ceOf R 1 0 3 l else 0) + (if j = 20 then ceOf R 1 0 4 l else 0) + (if j = 26 then ceOf R 1 0 5 l else 0) + (if j = 28 then ceOf R 1 0 6 l else 0) + (if j = 35 then ceOf R 1 0 7 l else 0) + (if j = 36 then ceOf R 1 0 8 l else 0) + (if j = 43 then ceOf R 1 0 9 l else 0) := by
  rw [cjGroup_1]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_1 (l : Fin 8) (j : Fin 48) : Cj l 1 j = (if j = 1 then ce 1 0 0 l else 0) + (if j = 5 then ce 1 0 1 l else 0) + (if j = 10 then ce 1 0 2 l else 0) + (if j = 15 then ce 1 0 3 l else 0) + (if j = 20 then ce 1 0 4 l else 0) + (if j = 26 then ce 1 0 5 l else 0) + (if j = 28 then ce 1 0 6 l else 0) + (if j = 35 then ce 1 0 7 l else 0) + (if j = 36 then ce 1 0 8 l else 0) + (if j = 43 then ce 1 0 9 l else 0) := by
  exact cjOf_1 raw l j
theorem a48_1 (z : ℝ) (j : Fin 48) : A48 z 1 j = (if j = 1 then ae z 1 0 0 else 0) + (if j = 5 then ae z 1 0 1 else 0) + (if j = 10 then ae z 1 0 2 else 0) + (if j = 15 then ae z 1 0 3 else 0) + (if j = 20 then ae z 1 0 4 else 0) + (if j = 26 then ae z 1 0 5 else 0) + (if j = 28 then ae z 1 0 6 else 0) + (if j = 35 then ae z 1 0 7 else 0) + (if j = 36 then ae z 1 0 8 else 0) + (if j = 43 then ae z 1 0 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_1]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_1 (z : ℝ) (j : Fin 48) : B48 z 1 j = (if j = 1 then be z 1 0 0 else 0) + (if j = 5 then be z 1 0 1 else 0) + (if j = 10 then be z 1 0 2 else 0) + (if j = 15 then be z 1 0 3 else 0) + (if j = 20 then be z 1 0 4 else 0) + (if j = 26 then be z 1 0 5 else 0) + (if j = 28 then be z 1 0 6 else 0) + (if j = 35 then be z 1 0 7 else 0) + (if j = 36 then be z 1 0 8 else 0) + (if j = 43 then be z 1 0 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_1]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_5 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 5 j = if j.val ∈ idx 1 then ceOf R 1 1 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_5 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 5 j = (if j = 1 then ceOf R 1 1 0 l else 0) + (if j = 5 then ceOf R 1 1 1 l else 0) + (if j = 10 then ceOf R 1 1 2 l else 0) + (if j = 15 then ceOf R 1 1 3 l else 0) + (if j = 20 then ceOf R 1 1 4 l else 0) + (if j = 26 then ceOf R 1 1 5 l else 0) + (if j = 28 then ceOf R 1 1 6 l else 0) + (if j = 35 then ceOf R 1 1 7 l else 0) + (if j = 36 then ceOf R 1 1 8 l else 0) + (if j = 43 then ceOf R 1 1 9 l else 0) := by
  rw [cjGroup_5]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_5 (l : Fin 8) (j : Fin 48) : Cj l 5 j = (if j = 1 then ce 1 1 0 l else 0) + (if j = 5 then ce 1 1 1 l else 0) + (if j = 10 then ce 1 1 2 l else 0) + (if j = 15 then ce 1 1 3 l else 0) + (if j = 20 then ce 1 1 4 l else 0) + (if j = 26 then ce 1 1 5 l else 0) + (if j = 28 then ce 1 1 6 l else 0) + (if j = 35 then ce 1 1 7 l else 0) + (if j = 36 then ce 1 1 8 l else 0) + (if j = 43 then ce 1 1 9 l else 0) := by
  exact cjOf_5 raw l j
theorem a48_5 (z : ℝ) (j : Fin 48) : A48 z 5 j = (if j = 1 then ae z 1 1 0 else 0) + (if j = 5 then ae z 1 1 1 else 0) + (if j = 10 then ae z 1 1 2 else 0) + (if j = 15 then ae z 1 1 3 else 0) + (if j = 20 then ae z 1 1 4 else 0) + (if j = 26 then ae z 1 1 5 else 0) + (if j = 28 then ae z 1 1 6 else 0) + (if j = 35 then ae z 1 1 7 else 0) + (if j = 36 then ae z 1 1 8 else 0) + (if j = 43 then ae z 1 1 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_5]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_5 (z : ℝ) (j : Fin 48) : B48 z 5 j = (if j = 1 then be z 1 1 0 else 0) + (if j = 5 then be z 1 1 1 else 0) + (if j = 10 then be z 1 1 2 else 0) + (if j = 15 then be z 1 1 3 else 0) + (if j = 20 then be z 1 1 4 else 0) + (if j = 26 then be z 1 1 5 else 0) + (if j = 28 then be z 1 1 6 else 0) + (if j = 35 then be z 1 1 7 else 0) + (if j = 36 then be z 1 1 8 else 0) + (if j = 43 then be z 1 1 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_5]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_10 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 10 j = if j.val ∈ idx 1 then ceOf R 1 2 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_10 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 10 j = (if j = 1 then ceOf R 1 2 0 l else 0) + (if j = 5 then ceOf R 1 2 1 l else 0) + (if j = 10 then ceOf R 1 2 2 l else 0) + (if j = 15 then ceOf R 1 2 3 l else 0) + (if j = 20 then ceOf R 1 2 4 l else 0) + (if j = 26 then ceOf R 1 2 5 l else 0) + (if j = 28 then ceOf R 1 2 6 l else 0) + (if j = 35 then ceOf R 1 2 7 l else 0) + (if j = 36 then ceOf R 1 2 8 l else 0) + (if j = 43 then ceOf R 1 2 9 l else 0) := by
  rw [cjGroup_10]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_10 (l : Fin 8) (j : Fin 48) : Cj l 10 j = (if j = 1 then ce 1 2 0 l else 0) + (if j = 5 then ce 1 2 1 l else 0) + (if j = 10 then ce 1 2 2 l else 0) + (if j = 15 then ce 1 2 3 l else 0) + (if j = 20 then ce 1 2 4 l else 0) + (if j = 26 then ce 1 2 5 l else 0) + (if j = 28 then ce 1 2 6 l else 0) + (if j = 35 then ce 1 2 7 l else 0) + (if j = 36 then ce 1 2 8 l else 0) + (if j = 43 then ce 1 2 9 l else 0) := by
  exact cjOf_10 raw l j
theorem a48_10 (z : ℝ) (j : Fin 48) : A48 z 10 j = (if j = 1 then ae z 1 2 0 else 0) + (if j = 5 then ae z 1 2 1 else 0) + (if j = 10 then ae z 1 2 2 else 0) + (if j = 15 then ae z 1 2 3 else 0) + (if j = 20 then ae z 1 2 4 else 0) + (if j = 26 then ae z 1 2 5 else 0) + (if j = 28 then ae z 1 2 6 else 0) + (if j = 35 then ae z 1 2 7 else 0) + (if j = 36 then ae z 1 2 8 else 0) + (if j = 43 then ae z 1 2 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_10]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_10 (z : ℝ) (j : Fin 48) : B48 z 10 j = (if j = 1 then be z 1 2 0 else 0) + (if j = 5 then be z 1 2 1 else 0) + (if j = 10 then be z 1 2 2 else 0) + (if j = 15 then be z 1 2 3 else 0) + (if j = 20 then be z 1 2 4 else 0) + (if j = 26 then be z 1 2 5 else 0) + (if j = 28 then be z 1 2 6 else 0) + (if j = 35 then be z 1 2 7 else 0) + (if j = 36 then be z 1 2 8 else 0) + (if j = 43 then be z 1 2 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_10]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_15 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 15 j = if j.val ∈ idx 1 then ceOf R 1 3 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_15 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 15 j = (if j = 1 then ceOf R 1 3 0 l else 0) + (if j = 5 then ceOf R 1 3 1 l else 0) + (if j = 10 then ceOf R 1 3 2 l else 0) + (if j = 15 then ceOf R 1 3 3 l else 0) + (if j = 20 then ceOf R 1 3 4 l else 0) + (if j = 26 then ceOf R 1 3 5 l else 0) + (if j = 28 then ceOf R 1 3 6 l else 0) + (if j = 35 then ceOf R 1 3 7 l else 0) + (if j = 36 then ceOf R 1 3 8 l else 0) + (if j = 43 then ceOf R 1 3 9 l else 0) := by
  rw [cjGroup_15]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_15 (l : Fin 8) (j : Fin 48) : Cj l 15 j = (if j = 1 then ce 1 3 0 l else 0) + (if j = 5 then ce 1 3 1 l else 0) + (if j = 10 then ce 1 3 2 l else 0) + (if j = 15 then ce 1 3 3 l else 0) + (if j = 20 then ce 1 3 4 l else 0) + (if j = 26 then ce 1 3 5 l else 0) + (if j = 28 then ce 1 3 6 l else 0) + (if j = 35 then ce 1 3 7 l else 0) + (if j = 36 then ce 1 3 8 l else 0) + (if j = 43 then ce 1 3 9 l else 0) := by
  exact cjOf_15 raw l j
theorem a48_15 (z : ℝ) (j : Fin 48) : A48 z 15 j = (if j = 1 then ae z 1 3 0 else 0) + (if j = 5 then ae z 1 3 1 else 0) + (if j = 10 then ae z 1 3 2 else 0) + (if j = 15 then ae z 1 3 3 else 0) + (if j = 20 then ae z 1 3 4 else 0) + (if j = 26 then ae z 1 3 5 else 0) + (if j = 28 then ae z 1 3 6 else 0) + (if j = 35 then ae z 1 3 7 else 0) + (if j = 36 then ae z 1 3 8 else 0) + (if j = 43 then ae z 1 3 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_15]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_15 (z : ℝ) (j : Fin 48) : B48 z 15 j = (if j = 1 then be z 1 3 0 else 0) + (if j = 5 then be z 1 3 1 else 0) + (if j = 10 then be z 1 3 2 else 0) + (if j = 15 then be z 1 3 3 else 0) + (if j = 20 then be z 1 3 4 else 0) + (if j = 26 then be z 1 3 5 else 0) + (if j = 28 then be z 1 3 6 else 0) + (if j = 35 then be z 1 3 7 else 0) + (if j = 36 then be z 1 3 8 else 0) + (if j = 43 then be z 1 3 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_15]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_20 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 20 j = if j.val ∈ idx 1 then ceOf R 1 4 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_20 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 20 j = (if j = 1 then ceOf R 1 4 0 l else 0) + (if j = 5 then ceOf R 1 4 1 l else 0) + (if j = 10 then ceOf R 1 4 2 l else 0) + (if j = 15 then ceOf R 1 4 3 l else 0) + (if j = 20 then ceOf R 1 4 4 l else 0) + (if j = 26 then ceOf R 1 4 5 l else 0) + (if j = 28 then ceOf R 1 4 6 l else 0) + (if j = 35 then ceOf R 1 4 7 l else 0) + (if j = 36 then ceOf R 1 4 8 l else 0) + (if j = 43 then ceOf R 1 4 9 l else 0) := by
  rw [cjGroup_20]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_20 (l : Fin 8) (j : Fin 48) : Cj l 20 j = (if j = 1 then ce 1 4 0 l else 0) + (if j = 5 then ce 1 4 1 l else 0) + (if j = 10 then ce 1 4 2 l else 0) + (if j = 15 then ce 1 4 3 l else 0) + (if j = 20 then ce 1 4 4 l else 0) + (if j = 26 then ce 1 4 5 l else 0) + (if j = 28 then ce 1 4 6 l else 0) + (if j = 35 then ce 1 4 7 l else 0) + (if j = 36 then ce 1 4 8 l else 0) + (if j = 43 then ce 1 4 9 l else 0) := by
  exact cjOf_20 raw l j
theorem a48_20 (z : ℝ) (j : Fin 48) : A48 z 20 j = (if j = 1 then ae z 1 4 0 else 0) + (if j = 5 then ae z 1 4 1 else 0) + (if j = 10 then ae z 1 4 2 else 0) + (if j = 15 then ae z 1 4 3 else 0) + (if j = 20 then ae z 1 4 4 else 0) + (if j = 26 then ae z 1 4 5 else 0) + (if j = 28 then ae z 1 4 6 else 0) + (if j = 35 then ae z 1 4 7 else 0) + (if j = 36 then ae z 1 4 8 else 0) + (if j = 43 then ae z 1 4 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_20]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_20 (z : ℝ) (j : Fin 48) : B48 z 20 j = (if j = 1 then be z 1 4 0 else 0) + (if j = 5 then be z 1 4 1 else 0) + (if j = 10 then be z 1 4 2 else 0) + (if j = 15 then be z 1 4 3 else 0) + (if j = 20 then be z 1 4 4 else 0) + (if j = 26 then be z 1 4 5 else 0) + (if j = 28 then be z 1 4 6 else 0) + (if j = 35 then be z 1 4 7 else 0) + (if j = 36 then be z 1 4 8 else 0) + (if j = 43 then be z 1 4 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_20]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_26 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 26 j = if j.val ∈ idx 1 then ceOf R 1 5 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_26 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 26 j = (if j = 1 then ceOf R 1 5 0 l else 0) + (if j = 5 then ceOf R 1 5 1 l else 0) + (if j = 10 then ceOf R 1 5 2 l else 0) + (if j = 15 then ceOf R 1 5 3 l else 0) + (if j = 20 then ceOf R 1 5 4 l else 0) + (if j = 26 then ceOf R 1 5 5 l else 0) + (if j = 28 then ceOf R 1 5 6 l else 0) + (if j = 35 then ceOf R 1 5 7 l else 0) + (if j = 36 then ceOf R 1 5 8 l else 0) + (if j = 43 then ceOf R 1 5 9 l else 0) := by
  rw [cjGroup_26]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_26 (l : Fin 8) (j : Fin 48) : Cj l 26 j = (if j = 1 then ce 1 5 0 l else 0) + (if j = 5 then ce 1 5 1 l else 0) + (if j = 10 then ce 1 5 2 l else 0) + (if j = 15 then ce 1 5 3 l else 0) + (if j = 20 then ce 1 5 4 l else 0) + (if j = 26 then ce 1 5 5 l else 0) + (if j = 28 then ce 1 5 6 l else 0) + (if j = 35 then ce 1 5 7 l else 0) + (if j = 36 then ce 1 5 8 l else 0) + (if j = 43 then ce 1 5 9 l else 0) := by
  exact cjOf_26 raw l j
theorem a48_26 (z : ℝ) (j : Fin 48) : A48 z 26 j = (if j = 1 then ae z 1 5 0 else 0) + (if j = 5 then ae z 1 5 1 else 0) + (if j = 10 then ae z 1 5 2 else 0) + (if j = 15 then ae z 1 5 3 else 0) + (if j = 20 then ae z 1 5 4 else 0) + (if j = 26 then ae z 1 5 5 else 0) + (if j = 28 then ae z 1 5 6 else 0) + (if j = 35 then ae z 1 5 7 else 0) + (if j = 36 then ae z 1 5 8 else 0) + (if j = 43 then ae z 1 5 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_26]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_26 (z : ℝ) (j : Fin 48) : B48 z 26 j = (if j = 1 then be z 1 5 0 else 0) + (if j = 5 then be z 1 5 1 else 0) + (if j = 10 then be z 1 5 2 else 0) + (if j = 15 then be z 1 5 3 else 0) + (if j = 20 then be z 1 5 4 else 0) + (if j = 26 then be z 1 5 5 else 0) + (if j = 28 then be z 1 5 6 else 0) + (if j = 35 then be z 1 5 7 else 0) + (if j = 36 then be z 1 5 8 else 0) + (if j = 43 then be z 1 5 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_26]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_28 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 28 j = if j.val ∈ idx 1 then ceOf R 1 6 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_28 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 28 j = (if j = 1 then ceOf R 1 6 0 l else 0) + (if j = 5 then ceOf R 1 6 1 l else 0) + (if j = 10 then ceOf R 1 6 2 l else 0) + (if j = 15 then ceOf R 1 6 3 l else 0) + (if j = 20 then ceOf R 1 6 4 l else 0) + (if j = 26 then ceOf R 1 6 5 l else 0) + (if j = 28 then ceOf R 1 6 6 l else 0) + (if j = 35 then ceOf R 1 6 7 l else 0) + (if j = 36 then ceOf R 1 6 8 l else 0) + (if j = 43 then ceOf R 1 6 9 l else 0) := by
  rw [cjGroup_28]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_28 (l : Fin 8) (j : Fin 48) : Cj l 28 j = (if j = 1 then ce 1 6 0 l else 0) + (if j = 5 then ce 1 6 1 l else 0) + (if j = 10 then ce 1 6 2 l else 0) + (if j = 15 then ce 1 6 3 l else 0) + (if j = 20 then ce 1 6 4 l else 0) + (if j = 26 then ce 1 6 5 l else 0) + (if j = 28 then ce 1 6 6 l else 0) + (if j = 35 then ce 1 6 7 l else 0) + (if j = 36 then ce 1 6 8 l else 0) + (if j = 43 then ce 1 6 9 l else 0) := by
  exact cjOf_28 raw l j
theorem a48_28 (z : ℝ) (j : Fin 48) : A48 z 28 j = (if j = 1 then ae z 1 6 0 else 0) + (if j = 5 then ae z 1 6 1 else 0) + (if j = 10 then ae z 1 6 2 else 0) + (if j = 15 then ae z 1 6 3 else 0) + (if j = 20 then ae z 1 6 4 else 0) + (if j = 26 then ae z 1 6 5 else 0) + (if j = 28 then ae z 1 6 6 else 0) + (if j = 35 then ae z 1 6 7 else 0) + (if j = 36 then ae z 1 6 8 else 0) + (if j = 43 then ae z 1 6 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_28]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_28 (z : ℝ) (j : Fin 48) : B48 z 28 j = (if j = 1 then be z 1 6 0 else 0) + (if j = 5 then be z 1 6 1 else 0) + (if j = 10 then be z 1 6 2 else 0) + (if j = 15 then be z 1 6 3 else 0) + (if j = 20 then be z 1 6 4 else 0) + (if j = 26 then be z 1 6 5 else 0) + (if j = 28 then be z 1 6 6 else 0) + (if j = 35 then be z 1 6 7 else 0) + (if j = 36 then be z 1 6 8 else 0) + (if j = 43 then be z 1 6 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_28]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_35 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 35 j = if j.val ∈ idx 1 then ceOf R 1 7 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_35 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 35 j = (if j = 1 then ceOf R 1 7 0 l else 0) + (if j = 5 then ceOf R 1 7 1 l else 0) + (if j = 10 then ceOf R 1 7 2 l else 0) + (if j = 15 then ceOf R 1 7 3 l else 0) + (if j = 20 then ceOf R 1 7 4 l else 0) + (if j = 26 then ceOf R 1 7 5 l else 0) + (if j = 28 then ceOf R 1 7 6 l else 0) + (if j = 35 then ceOf R 1 7 7 l else 0) + (if j = 36 then ceOf R 1 7 8 l else 0) + (if j = 43 then ceOf R 1 7 9 l else 0) := by
  rw [cjGroup_35]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_35 (l : Fin 8) (j : Fin 48) : Cj l 35 j = (if j = 1 then ce 1 7 0 l else 0) + (if j = 5 then ce 1 7 1 l else 0) + (if j = 10 then ce 1 7 2 l else 0) + (if j = 15 then ce 1 7 3 l else 0) + (if j = 20 then ce 1 7 4 l else 0) + (if j = 26 then ce 1 7 5 l else 0) + (if j = 28 then ce 1 7 6 l else 0) + (if j = 35 then ce 1 7 7 l else 0) + (if j = 36 then ce 1 7 8 l else 0) + (if j = 43 then ce 1 7 9 l else 0) := by
  exact cjOf_35 raw l j
theorem a48_35 (z : ℝ) (j : Fin 48) : A48 z 35 j = (if j = 1 then ae z 1 7 0 else 0) + (if j = 5 then ae z 1 7 1 else 0) + (if j = 10 then ae z 1 7 2 else 0) + (if j = 15 then ae z 1 7 3 else 0) + (if j = 20 then ae z 1 7 4 else 0) + (if j = 26 then ae z 1 7 5 else 0) + (if j = 28 then ae z 1 7 6 else 0) + (if j = 35 then ae z 1 7 7 else 0) + (if j = 36 then ae z 1 7 8 else 0) + (if j = 43 then ae z 1 7 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_35]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_35 (z : ℝ) (j : Fin 48) : B48 z 35 j = (if j = 1 then be z 1 7 0 else 0) + (if j = 5 then be z 1 7 1 else 0) + (if j = 10 then be z 1 7 2 else 0) + (if j = 15 then be z 1 7 3 else 0) + (if j = 20 then be z 1 7 4 else 0) + (if j = 26 then be z 1 7 5 else 0) + (if j = 28 then be z 1 7 6 else 0) + (if j = 35 then be z 1 7 7 else 0) + (if j = 36 then be z 1 7 8 else 0) + (if j = 43 then be z 1 7 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_35]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_36 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 36 j = if j.val ∈ idx 1 then ceOf R 1 8 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_36 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 36 j = (if j = 1 then ceOf R 1 8 0 l else 0) + (if j = 5 then ceOf R 1 8 1 l else 0) + (if j = 10 then ceOf R 1 8 2 l else 0) + (if j = 15 then ceOf R 1 8 3 l else 0) + (if j = 20 then ceOf R 1 8 4 l else 0) + (if j = 26 then ceOf R 1 8 5 l else 0) + (if j = 28 then ceOf R 1 8 6 l else 0) + (if j = 35 then ceOf R 1 8 7 l else 0) + (if j = 36 then ceOf R 1 8 8 l else 0) + (if j = 43 then ceOf R 1 8 9 l else 0) := by
  rw [cjGroup_36]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_36 (l : Fin 8) (j : Fin 48) : Cj l 36 j = (if j = 1 then ce 1 8 0 l else 0) + (if j = 5 then ce 1 8 1 l else 0) + (if j = 10 then ce 1 8 2 l else 0) + (if j = 15 then ce 1 8 3 l else 0) + (if j = 20 then ce 1 8 4 l else 0) + (if j = 26 then ce 1 8 5 l else 0) + (if j = 28 then ce 1 8 6 l else 0) + (if j = 35 then ce 1 8 7 l else 0) + (if j = 36 then ce 1 8 8 l else 0) + (if j = 43 then ce 1 8 9 l else 0) := by
  exact cjOf_36 raw l j
theorem a48_36 (z : ℝ) (j : Fin 48) : A48 z 36 j = (if j = 1 then ae z 1 8 0 else 0) + (if j = 5 then ae z 1 8 1 else 0) + (if j = 10 then ae z 1 8 2 else 0) + (if j = 15 then ae z 1 8 3 else 0) + (if j = 20 then ae z 1 8 4 else 0) + (if j = 26 then ae z 1 8 5 else 0) + (if j = 28 then ae z 1 8 6 else 0) + (if j = 35 then ae z 1 8 7 else 0) + (if j = 36 then ae z 1 8 8 else 0) + (if j = 43 then ae z 1 8 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_36]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_36 (z : ℝ) (j : Fin 48) : B48 z 36 j = (if j = 1 then be z 1 8 0 else 0) + (if j = 5 then be z 1 8 1 else 0) + (if j = 10 then be z 1 8 2 else 0) + (if j = 15 then be z 1 8 3 else 0) + (if j = 20 then be z 1 8 4 else 0) + (if j = 26 then be z 1 8 5 else 0) + (if j = 28 then be z 1 8 6 else 0) + (if j = 35 then be z 1 8 7 else 0) + (if j = 36 then be z 1 8 8 else 0) + (if j = 43 then be z 1 8 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_36]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_43 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 43 j = if j.val ∈ idx 1 then ceOf R 1 9 ((idx 1).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
set_option maxHeartbeats 400000 in
theorem cjOf_43 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 43 j = (if j = 1 then ceOf R 1 9 0 l else 0) + (if j = 5 then ceOf R 1 9 1 l else 0) + (if j = 10 then ceOf R 1 9 2 l else 0) + (if j = 15 then ceOf R 1 9 3 l else 0) + (if j = 20 then ceOf R 1 9 4 l else 0) + (if j = 26 then ceOf R 1 9 5 l else 0) + (if j = 28 then ceOf R 1 9 6 l else 0) + (if j = 35 then ceOf R 1 9 7 l else 0) + (if j = 36 then ceOf R 1 9 8 l else 0) + (if j = 43 then ceOf R 1 9 9 l else 0) := by
  rw [cjGroup_43]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_43 (l : Fin 8) (j : Fin 48) : Cj l 43 j = (if j = 1 then ce 1 9 0 l else 0) + (if j = 5 then ce 1 9 1 l else 0) + (if j = 10 then ce 1 9 2 l else 0) + (if j = 15 then ce 1 9 3 l else 0) + (if j = 20 then ce 1 9 4 l else 0) + (if j = 26 then ce 1 9 5 l else 0) + (if j = 28 then ce 1 9 6 l else 0) + (if j = 35 then ce 1 9 7 l else 0) + (if j = 36 then ce 1 9 8 l else 0) + (if j = 43 then ce 1 9 9 l else 0) := by
  exact cjOf_43 raw l j
theorem a48_43 (z : ℝ) (j : Fin 48) : A48 z 43 j = (if j = 1 then ae z 1 9 0 else 0) + (if j = 5 then ae z 1 9 1 else 0) + (if j = 10 then ae z 1 9 2 else 0) + (if j = 15 then ae z 1 9 3 else 0) + (if j = 20 then ae z 1 9 4 else 0) + (if j = 26 then ae z 1 9 5 else 0) + (if j = 28 then ae z 1 9 6 else 0) + (if j = 35 then ae z 1 9 7 else 0) + (if j = 36 then ae z 1 9 8 else 0) + (if j = 43 then ae z 1 9 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_43]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_43 (z : ℝ) (j : Fin 48) : B48 z 43 j = (if j = 1 then be z 1 9 0 else 0) + (if j = 5 then be z 1 9 1 else 0) + (if j = 10 then be z 1 9 2 else 0) + (if j = 15 then be z 1 9 3 else 0) + (if j = 20 then be z 1 9 4 else 0) + (if j = 26 then be z 1 9 5 else 0) + (if j = 28 then be z 1 9 6 else 0) + (if j = 35 then be z 1 9 7 else 0) + (if j = 36 then be z 1 9 8 else 0) + (if j = 43 then be z 1 9 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_43]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_2 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 2 j = if j.val ∈ idx 2 then ceOf R 2 0 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_2 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 2 j = (if j = 2 then ceOf R 2 0 0 l else 0) + (if j = 4 then ceOf R 2 0 1 l else 0) + (if j = 11 then ceOf R 2 0 2 l else 0) + (if j = 12 then ceOf R 2 0 3 l else 0) + (if j = 19 then ceOf R 2 0 4 l else 0) + (if j = 25 then ceOf R 2 0 5 l else 0) + (if j = 29 then ceOf R 2 0 6 l else 0) + (if j = 34 then ceOf R 2 0 7 l else 0) + (if j = 39 then ceOf R 2 0 8 l else 0) + (if j = 44 then ceOf R 2 0 9 l else 0) := by
  rw [cjGroup_2]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_2 (l : Fin 8) (j : Fin 48) : Cj l 2 j = (if j = 2 then ce 2 0 0 l else 0) + (if j = 4 then ce 2 0 1 l else 0) + (if j = 11 then ce 2 0 2 l else 0) + (if j = 12 then ce 2 0 3 l else 0) + (if j = 19 then ce 2 0 4 l else 0) + (if j = 25 then ce 2 0 5 l else 0) + (if j = 29 then ce 2 0 6 l else 0) + (if j = 34 then ce 2 0 7 l else 0) + (if j = 39 then ce 2 0 8 l else 0) + (if j = 44 then ce 2 0 9 l else 0) := by
  exact cjOf_2 raw l j
theorem a48_2 (z : ℝ) (j : Fin 48) : A48 z 2 j = (if j = 2 then ae z 2 0 0 else 0) + (if j = 4 then ae z 2 0 1 else 0) + (if j = 11 then ae z 2 0 2 else 0) + (if j = 12 then ae z 2 0 3 else 0) + (if j = 19 then ae z 2 0 4 else 0) + (if j = 25 then ae z 2 0 5 else 0) + (if j = 29 then ae z 2 0 6 else 0) + (if j = 34 then ae z 2 0 7 else 0) + (if j = 39 then ae z 2 0 8 else 0) + (if j = 44 then ae z 2 0 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_2]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_2 (z : ℝ) (j : Fin 48) : B48 z 2 j = (if j = 2 then be z 2 0 0 else 0) + (if j = 4 then be z 2 0 1 else 0) + (if j = 11 then be z 2 0 2 else 0) + (if j = 12 then be z 2 0 3 else 0) + (if j = 19 then be z 2 0 4 else 0) + (if j = 25 then be z 2 0 5 else 0) + (if j = 29 then be z 2 0 6 else 0) + (if j = 34 then be z 2 0 7 else 0) + (if j = 39 then be z 2 0 8 else 0) + (if j = 44 then be z 2 0 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_2]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_4 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 4 j = if j.val ∈ idx 2 then ceOf R 2 1 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_4 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 4 j = (if j = 2 then ceOf R 2 1 0 l else 0) + (if j = 4 then ceOf R 2 1 1 l else 0) + (if j = 11 then ceOf R 2 1 2 l else 0) + (if j = 12 then ceOf R 2 1 3 l else 0) + (if j = 19 then ceOf R 2 1 4 l else 0) + (if j = 25 then ceOf R 2 1 5 l else 0) + (if j = 29 then ceOf R 2 1 6 l else 0) + (if j = 34 then ceOf R 2 1 7 l else 0) + (if j = 39 then ceOf R 2 1 8 l else 0) + (if j = 44 then ceOf R 2 1 9 l else 0) := by
  rw [cjGroup_4]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_4 (l : Fin 8) (j : Fin 48) : Cj l 4 j = (if j = 2 then ce 2 1 0 l else 0) + (if j = 4 then ce 2 1 1 l else 0) + (if j = 11 then ce 2 1 2 l else 0) + (if j = 12 then ce 2 1 3 l else 0) + (if j = 19 then ce 2 1 4 l else 0) + (if j = 25 then ce 2 1 5 l else 0) + (if j = 29 then ce 2 1 6 l else 0) + (if j = 34 then ce 2 1 7 l else 0) + (if j = 39 then ce 2 1 8 l else 0) + (if j = 44 then ce 2 1 9 l else 0) := by
  exact cjOf_4 raw l j
theorem a48_4 (z : ℝ) (j : Fin 48) : A48 z 4 j = (if j = 2 then ae z 2 1 0 else 0) + (if j = 4 then ae z 2 1 1 else 0) + (if j = 11 then ae z 2 1 2 else 0) + (if j = 12 then ae z 2 1 3 else 0) + (if j = 19 then ae z 2 1 4 else 0) + (if j = 25 then ae z 2 1 5 else 0) + (if j = 29 then ae z 2 1 6 else 0) + (if j = 34 then ae z 2 1 7 else 0) + (if j = 39 then ae z 2 1 8 else 0) + (if j = 44 then ae z 2 1 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_4]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_4 (z : ℝ) (j : Fin 48) : B48 z 4 j = (if j = 2 then be z 2 1 0 else 0) + (if j = 4 then be z 2 1 1 else 0) + (if j = 11 then be z 2 1 2 else 0) + (if j = 12 then be z 2 1 3 else 0) + (if j = 19 then be z 2 1 4 else 0) + (if j = 25 then be z 2 1 5 else 0) + (if j = 29 then be z 2 1 6 else 0) + (if j = 34 then be z 2 1 7 else 0) + (if j = 39 then be z 2 1 8 else 0) + (if j = 44 then be z 2 1 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_4]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_11 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 11 j = if j.val ∈ idx 2 then ceOf R 2 2 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_11 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 11 j = (if j = 2 then ceOf R 2 2 0 l else 0) + (if j = 4 then ceOf R 2 2 1 l else 0) + (if j = 11 then ceOf R 2 2 2 l else 0) + (if j = 12 then ceOf R 2 2 3 l else 0) + (if j = 19 then ceOf R 2 2 4 l else 0) + (if j = 25 then ceOf R 2 2 5 l else 0) + (if j = 29 then ceOf R 2 2 6 l else 0) + (if j = 34 then ceOf R 2 2 7 l else 0) + (if j = 39 then ceOf R 2 2 8 l else 0) + (if j = 44 then ceOf R 2 2 9 l else 0) := by
  rw [cjGroup_11]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_11 (l : Fin 8) (j : Fin 48) : Cj l 11 j = (if j = 2 then ce 2 2 0 l else 0) + (if j = 4 then ce 2 2 1 l else 0) + (if j = 11 then ce 2 2 2 l else 0) + (if j = 12 then ce 2 2 3 l else 0) + (if j = 19 then ce 2 2 4 l else 0) + (if j = 25 then ce 2 2 5 l else 0) + (if j = 29 then ce 2 2 6 l else 0) + (if j = 34 then ce 2 2 7 l else 0) + (if j = 39 then ce 2 2 8 l else 0) + (if j = 44 then ce 2 2 9 l else 0) := by
  exact cjOf_11 raw l j
theorem a48_11 (z : ℝ) (j : Fin 48) : A48 z 11 j = (if j = 2 then ae z 2 2 0 else 0) + (if j = 4 then ae z 2 2 1 else 0) + (if j = 11 then ae z 2 2 2 else 0) + (if j = 12 then ae z 2 2 3 else 0) + (if j = 19 then ae z 2 2 4 else 0) + (if j = 25 then ae z 2 2 5 else 0) + (if j = 29 then ae z 2 2 6 else 0) + (if j = 34 then ae z 2 2 7 else 0) + (if j = 39 then ae z 2 2 8 else 0) + (if j = 44 then ae z 2 2 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_11]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_11 (z : ℝ) (j : Fin 48) : B48 z 11 j = (if j = 2 then be z 2 2 0 else 0) + (if j = 4 then be z 2 2 1 else 0) + (if j = 11 then be z 2 2 2 else 0) + (if j = 12 then be z 2 2 3 else 0) + (if j = 19 then be z 2 2 4 else 0) + (if j = 25 then be z 2 2 5 else 0) + (if j = 29 then be z 2 2 6 else 0) + (if j = 34 then be z 2 2 7 else 0) + (if j = 39 then be z 2 2 8 else 0) + (if j = 44 then be z 2 2 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_11]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_12 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 12 j = if j.val ∈ idx 2 then ceOf R 2 3 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_12 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 12 j = (if j = 2 then ceOf R 2 3 0 l else 0) + (if j = 4 then ceOf R 2 3 1 l else 0) + (if j = 11 then ceOf R 2 3 2 l else 0) + (if j = 12 then ceOf R 2 3 3 l else 0) + (if j = 19 then ceOf R 2 3 4 l else 0) + (if j = 25 then ceOf R 2 3 5 l else 0) + (if j = 29 then ceOf R 2 3 6 l else 0) + (if j = 34 then ceOf R 2 3 7 l else 0) + (if j = 39 then ceOf R 2 3 8 l else 0) + (if j = 44 then ceOf R 2 3 9 l else 0) := by
  rw [cjGroup_12]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_12 (l : Fin 8) (j : Fin 48) : Cj l 12 j = (if j = 2 then ce 2 3 0 l else 0) + (if j = 4 then ce 2 3 1 l else 0) + (if j = 11 then ce 2 3 2 l else 0) + (if j = 12 then ce 2 3 3 l else 0) + (if j = 19 then ce 2 3 4 l else 0) + (if j = 25 then ce 2 3 5 l else 0) + (if j = 29 then ce 2 3 6 l else 0) + (if j = 34 then ce 2 3 7 l else 0) + (if j = 39 then ce 2 3 8 l else 0) + (if j = 44 then ce 2 3 9 l else 0) := by
  exact cjOf_12 raw l j
theorem a48_12 (z : ℝ) (j : Fin 48) : A48 z 12 j = (if j = 2 then ae z 2 3 0 else 0) + (if j = 4 then ae z 2 3 1 else 0) + (if j = 11 then ae z 2 3 2 else 0) + (if j = 12 then ae z 2 3 3 else 0) + (if j = 19 then ae z 2 3 4 else 0) + (if j = 25 then ae z 2 3 5 else 0) + (if j = 29 then ae z 2 3 6 else 0) + (if j = 34 then ae z 2 3 7 else 0) + (if j = 39 then ae z 2 3 8 else 0) + (if j = 44 then ae z 2 3 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_12]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_12 (z : ℝ) (j : Fin 48) : B48 z 12 j = (if j = 2 then be z 2 3 0 else 0) + (if j = 4 then be z 2 3 1 else 0) + (if j = 11 then be z 2 3 2 else 0) + (if j = 12 then be z 2 3 3 else 0) + (if j = 19 then be z 2 3 4 else 0) + (if j = 25 then be z 2 3 5 else 0) + (if j = 29 then be z 2 3 6 else 0) + (if j = 34 then be z 2 3 7 else 0) + (if j = 39 then be z 2 3 8 else 0) + (if j = 44 then be z 2 3 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_12]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_19 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 19 j = if j.val ∈ idx 2 then ceOf R 2 4 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_19 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 19 j = (if j = 2 then ceOf R 2 4 0 l else 0) + (if j = 4 then ceOf R 2 4 1 l else 0) + (if j = 11 then ceOf R 2 4 2 l else 0) + (if j = 12 then ceOf R 2 4 3 l else 0) + (if j = 19 then ceOf R 2 4 4 l else 0) + (if j = 25 then ceOf R 2 4 5 l else 0) + (if j = 29 then ceOf R 2 4 6 l else 0) + (if j = 34 then ceOf R 2 4 7 l else 0) + (if j = 39 then ceOf R 2 4 8 l else 0) + (if j = 44 then ceOf R 2 4 9 l else 0) := by
  rw [cjGroup_19]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_19 (l : Fin 8) (j : Fin 48) : Cj l 19 j = (if j = 2 then ce 2 4 0 l else 0) + (if j = 4 then ce 2 4 1 l else 0) + (if j = 11 then ce 2 4 2 l else 0) + (if j = 12 then ce 2 4 3 l else 0) + (if j = 19 then ce 2 4 4 l else 0) + (if j = 25 then ce 2 4 5 l else 0) + (if j = 29 then ce 2 4 6 l else 0) + (if j = 34 then ce 2 4 7 l else 0) + (if j = 39 then ce 2 4 8 l else 0) + (if j = 44 then ce 2 4 9 l else 0) := by
  exact cjOf_19 raw l j
theorem a48_19 (z : ℝ) (j : Fin 48) : A48 z 19 j = (if j = 2 then ae z 2 4 0 else 0) + (if j = 4 then ae z 2 4 1 else 0) + (if j = 11 then ae z 2 4 2 else 0) + (if j = 12 then ae z 2 4 3 else 0) + (if j = 19 then ae z 2 4 4 else 0) + (if j = 25 then ae z 2 4 5 else 0) + (if j = 29 then ae z 2 4 6 else 0) + (if j = 34 then ae z 2 4 7 else 0) + (if j = 39 then ae z 2 4 8 else 0) + (if j = 44 then ae z 2 4 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_19]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_19 (z : ℝ) (j : Fin 48) : B48 z 19 j = (if j = 2 then be z 2 4 0 else 0) + (if j = 4 then be z 2 4 1 else 0) + (if j = 11 then be z 2 4 2 else 0) + (if j = 12 then be z 2 4 3 else 0) + (if j = 19 then be z 2 4 4 else 0) + (if j = 25 then be z 2 4 5 else 0) + (if j = 29 then be z 2 4 6 else 0) + (if j = 34 then be z 2 4 7 else 0) + (if j = 39 then be z 2 4 8 else 0) + (if j = 44 then be z 2 4 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_19]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_25 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 25 j = if j.val ∈ idx 2 then ceOf R 2 5 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_25 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 25 j = (if j = 2 then ceOf R 2 5 0 l else 0) + (if j = 4 then ceOf R 2 5 1 l else 0) + (if j = 11 then ceOf R 2 5 2 l else 0) + (if j = 12 then ceOf R 2 5 3 l else 0) + (if j = 19 then ceOf R 2 5 4 l else 0) + (if j = 25 then ceOf R 2 5 5 l else 0) + (if j = 29 then ceOf R 2 5 6 l else 0) + (if j = 34 then ceOf R 2 5 7 l else 0) + (if j = 39 then ceOf R 2 5 8 l else 0) + (if j = 44 then ceOf R 2 5 9 l else 0) := by
  rw [cjGroup_25]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_25 (l : Fin 8) (j : Fin 48) : Cj l 25 j = (if j = 2 then ce 2 5 0 l else 0) + (if j = 4 then ce 2 5 1 l else 0) + (if j = 11 then ce 2 5 2 l else 0) + (if j = 12 then ce 2 5 3 l else 0) + (if j = 19 then ce 2 5 4 l else 0) + (if j = 25 then ce 2 5 5 l else 0) + (if j = 29 then ce 2 5 6 l else 0) + (if j = 34 then ce 2 5 7 l else 0) + (if j = 39 then ce 2 5 8 l else 0) + (if j = 44 then ce 2 5 9 l else 0) := by
  exact cjOf_25 raw l j
theorem a48_25 (z : ℝ) (j : Fin 48) : A48 z 25 j = (if j = 2 then ae z 2 5 0 else 0) + (if j = 4 then ae z 2 5 1 else 0) + (if j = 11 then ae z 2 5 2 else 0) + (if j = 12 then ae z 2 5 3 else 0) + (if j = 19 then ae z 2 5 4 else 0) + (if j = 25 then ae z 2 5 5 else 0) + (if j = 29 then ae z 2 5 6 else 0) + (if j = 34 then ae z 2 5 7 else 0) + (if j = 39 then ae z 2 5 8 else 0) + (if j = 44 then ae z 2 5 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_25]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_25 (z : ℝ) (j : Fin 48) : B48 z 25 j = (if j = 2 then be z 2 5 0 else 0) + (if j = 4 then be z 2 5 1 else 0) + (if j = 11 then be z 2 5 2 else 0) + (if j = 12 then be z 2 5 3 else 0) + (if j = 19 then be z 2 5 4 else 0) + (if j = 25 then be z 2 5 5 else 0) + (if j = 29 then be z 2 5 6 else 0) + (if j = 34 then be z 2 5 7 else 0) + (if j = 39 then be z 2 5 8 else 0) + (if j = 44 then be z 2 5 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_25]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_29 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 29 j = if j.val ∈ idx 2 then ceOf R 2 6 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_29 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 29 j = (if j = 2 then ceOf R 2 6 0 l else 0) + (if j = 4 then ceOf R 2 6 1 l else 0) + (if j = 11 then ceOf R 2 6 2 l else 0) + (if j = 12 then ceOf R 2 6 3 l else 0) + (if j = 19 then ceOf R 2 6 4 l else 0) + (if j = 25 then ceOf R 2 6 5 l else 0) + (if j = 29 then ceOf R 2 6 6 l else 0) + (if j = 34 then ceOf R 2 6 7 l else 0) + (if j = 39 then ceOf R 2 6 8 l else 0) + (if j = 44 then ceOf R 2 6 9 l else 0) := by
  rw [cjGroup_29]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_29 (l : Fin 8) (j : Fin 48) : Cj l 29 j = (if j = 2 then ce 2 6 0 l else 0) + (if j = 4 then ce 2 6 1 l else 0) + (if j = 11 then ce 2 6 2 l else 0) + (if j = 12 then ce 2 6 3 l else 0) + (if j = 19 then ce 2 6 4 l else 0) + (if j = 25 then ce 2 6 5 l else 0) + (if j = 29 then ce 2 6 6 l else 0) + (if j = 34 then ce 2 6 7 l else 0) + (if j = 39 then ce 2 6 8 l else 0) + (if j = 44 then ce 2 6 9 l else 0) := by
  exact cjOf_29 raw l j
theorem a48_29 (z : ℝ) (j : Fin 48) : A48 z 29 j = (if j = 2 then ae z 2 6 0 else 0) + (if j = 4 then ae z 2 6 1 else 0) + (if j = 11 then ae z 2 6 2 else 0) + (if j = 12 then ae z 2 6 3 else 0) + (if j = 19 then ae z 2 6 4 else 0) + (if j = 25 then ae z 2 6 5 else 0) + (if j = 29 then ae z 2 6 6 else 0) + (if j = 34 then ae z 2 6 7 else 0) + (if j = 39 then ae z 2 6 8 else 0) + (if j = 44 then ae z 2 6 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_29]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_29 (z : ℝ) (j : Fin 48) : B48 z 29 j = (if j = 2 then be z 2 6 0 else 0) + (if j = 4 then be z 2 6 1 else 0) + (if j = 11 then be z 2 6 2 else 0) + (if j = 12 then be z 2 6 3 else 0) + (if j = 19 then be z 2 6 4 else 0) + (if j = 25 then be z 2 6 5 else 0) + (if j = 29 then be z 2 6 6 else 0) + (if j = 34 then be z 2 6 7 else 0) + (if j = 39 then be z 2 6 8 else 0) + (if j = 44 then be z 2 6 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_29]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_34 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 34 j = if j.val ∈ idx 2 then ceOf R 2 7 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_34 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 34 j = (if j = 2 then ceOf R 2 7 0 l else 0) + (if j = 4 then ceOf R 2 7 1 l else 0) + (if j = 11 then ceOf R 2 7 2 l else 0) + (if j = 12 then ceOf R 2 7 3 l else 0) + (if j = 19 then ceOf R 2 7 4 l else 0) + (if j = 25 then ceOf R 2 7 5 l else 0) + (if j = 29 then ceOf R 2 7 6 l else 0) + (if j = 34 then ceOf R 2 7 7 l else 0) + (if j = 39 then ceOf R 2 7 8 l else 0) + (if j = 44 then ceOf R 2 7 9 l else 0) := by
  rw [cjGroup_34]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_34 (l : Fin 8) (j : Fin 48) : Cj l 34 j = (if j = 2 then ce 2 7 0 l else 0) + (if j = 4 then ce 2 7 1 l else 0) + (if j = 11 then ce 2 7 2 l else 0) + (if j = 12 then ce 2 7 3 l else 0) + (if j = 19 then ce 2 7 4 l else 0) + (if j = 25 then ce 2 7 5 l else 0) + (if j = 29 then ce 2 7 6 l else 0) + (if j = 34 then ce 2 7 7 l else 0) + (if j = 39 then ce 2 7 8 l else 0) + (if j = 44 then ce 2 7 9 l else 0) := by
  exact cjOf_34 raw l j
theorem a48_34 (z : ℝ) (j : Fin 48) : A48 z 34 j = (if j = 2 then ae z 2 7 0 else 0) + (if j = 4 then ae z 2 7 1 else 0) + (if j = 11 then ae z 2 7 2 else 0) + (if j = 12 then ae z 2 7 3 else 0) + (if j = 19 then ae z 2 7 4 else 0) + (if j = 25 then ae z 2 7 5 else 0) + (if j = 29 then ae z 2 7 6 else 0) + (if j = 34 then ae z 2 7 7 else 0) + (if j = 39 then ae z 2 7 8 else 0) + (if j = 44 then ae z 2 7 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_34]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_34 (z : ℝ) (j : Fin 48) : B48 z 34 j = (if j = 2 then be z 2 7 0 else 0) + (if j = 4 then be z 2 7 1 else 0) + (if j = 11 then be z 2 7 2 else 0) + (if j = 12 then be z 2 7 3 else 0) + (if j = 19 then be z 2 7 4 else 0) + (if j = 25 then be z 2 7 5 else 0) + (if j = 29 then be z 2 7 6 else 0) + (if j = 34 then be z 2 7 7 else 0) + (if j = 39 then be z 2 7 8 else 0) + (if j = 44 then be z 2 7 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_34]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_39 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 39 j = if j.val ∈ idx 2 then ceOf R 2 8 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_39 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 39 j = (if j = 2 then ceOf R 2 8 0 l else 0) + (if j = 4 then ceOf R 2 8 1 l else 0) + (if j = 11 then ceOf R 2 8 2 l else 0) + (if j = 12 then ceOf R 2 8 3 l else 0) + (if j = 19 then ceOf R 2 8 4 l else 0) + (if j = 25 then ceOf R 2 8 5 l else 0) + (if j = 29 then ceOf R 2 8 6 l else 0) + (if j = 34 then ceOf R 2 8 7 l else 0) + (if j = 39 then ceOf R 2 8 8 l else 0) + (if j = 44 then ceOf R 2 8 9 l else 0) := by
  rw [cjGroup_39]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_39 (l : Fin 8) (j : Fin 48) : Cj l 39 j = (if j = 2 then ce 2 8 0 l else 0) + (if j = 4 then ce 2 8 1 l else 0) + (if j = 11 then ce 2 8 2 l else 0) + (if j = 12 then ce 2 8 3 l else 0) + (if j = 19 then ce 2 8 4 l else 0) + (if j = 25 then ce 2 8 5 l else 0) + (if j = 29 then ce 2 8 6 l else 0) + (if j = 34 then ce 2 8 7 l else 0) + (if j = 39 then ce 2 8 8 l else 0) + (if j = 44 then ce 2 8 9 l else 0) := by
  exact cjOf_39 raw l j
theorem a48_39 (z : ℝ) (j : Fin 48) : A48 z 39 j = (if j = 2 then ae z 2 8 0 else 0) + (if j = 4 then ae z 2 8 1 else 0) + (if j = 11 then ae z 2 8 2 else 0) + (if j = 12 then ae z 2 8 3 else 0) + (if j = 19 then ae z 2 8 4 else 0) + (if j = 25 then ae z 2 8 5 else 0) + (if j = 29 then ae z 2 8 6 else 0) + (if j = 34 then ae z 2 8 7 else 0) + (if j = 39 then ae z 2 8 8 else 0) + (if j = 44 then ae z 2 8 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_39]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_39 (z : ℝ) (j : Fin 48) : B48 z 39 j = (if j = 2 then be z 2 8 0 else 0) + (if j = 4 then be z 2 8 1 else 0) + (if j = 11 then be z 2 8 2 else 0) + (if j = 12 then be z 2 8 3 else 0) + (if j = 19 then be z 2 8 4 else 0) + (if j = 25 then be z 2 8 5 else 0) + (if j = 29 then be z 2 8 6 else 0) + (if j = 34 then be z 2 8 7 else 0) + (if j = 39 then be z 2 8 8 else 0) + (if j = 44 then be z 2 8 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_39]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
theorem cjGroup_44 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
    CjOf R l 44 j = if j.val ∈ idx 2 then ceOf R 2 9 ((idx 2).idxOf j.val) l else 0 := by
  norm_num [CjOf, ceOf, Fin.sum_univ_eight, idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, Fin.coe_ofNat_eq_mod]
  rfl
set_option maxHeartbeats 400000 in
theorem cjOf_44 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) : CjOf R l 44 j = (if j = 2 then ceOf R 2 9 0 l else 0) + (if j = 4 then ceOf R 2 9 1 l else 0) + (if j = 11 then ceOf R 2 9 2 l else 0) + (if j = 12 then ceOf R 2 9 3 l else 0) + (if j = 19 then ceOf R 2 9 4 l else 0) + (if j = 25 then ceOf R 2 9 5 l else 0) + (if j = 29 then ceOf R 2 9 6 l else 0) + (if j = 34 then ceOf R 2 9 7 l else 0) + (if j = 39 then ceOf R 2 9 8 l else 0) + (if j = 44 then ceOf R 2 9 9 l else 0) := by
  rw [cjGroup_44]
  fin_cases j <;> norm_num [idx0_657, idx1_657, idx2_657, idx3_657, idx4_657, idx5_657, idx6_657, idx7_657, ceOf, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem cj_44 (l : Fin 8) (j : Fin 48) : Cj l 44 j = (if j = 2 then ce 2 9 0 l else 0) + (if j = 4 then ce 2 9 1 l else 0) + (if j = 11 then ce 2 9 2 l else 0) + (if j = 12 then ce 2 9 3 l else 0) + (if j = 19 then ce 2 9 4 l else 0) + (if j = 25 then ce 2 9 5 l else 0) + (if j = 29 then ce 2 9 6 l else 0) + (if j = 34 then ce 2 9 7 l else 0) + (if j = 39 then ce 2 9 8 l else 0) + (if j = 44 then ce 2 9 9 l else 0) := by
  exact cjOf_44 raw l j
theorem a48_44 (z : ℝ) (j : Fin 48) : A48 z 44 j = (if j = 2 then ae z 2 9 0 else 0) + (if j = 4 then ae z 2 9 1 else 0) + (if j = 11 then ae z 2 9 2 else 0) + (if j = 12 then ae z 2 9 3 else 0) + (if j = 19 then ae z 2 9 4 else 0) + (if j = 25 then ae z 2 9 5 else 0) + (if j = 29 then ae z 2 9 6 else 0) + (if j = 34 then ae z 2 9 7 else 0) + (if j = 39 then ae z 2 9 8 else 0) + (if j = 44 then ae z 2 9 9 else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_44]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ae]
theorem b48_44 (z : ℝ) (j : Fin 48) : B48 z 44 j = (if j = 2 then be z 2 9 0 else 0) + (if j = 4 then be z 2 9 1 else 0) + (if j = 11 then be z 2 9 2 else 0) + (if j = 12 then be z 2 9 3 else 0) + (if j = 19 then be z 2 9 4 else 0) + (if j = 25 then be z 2 9 5 else 0) + (if j = 29 then be z 2 9 6 else 0) + (if j = 34 then be z 2 9 7 else 0) + (if j = 39 then be z 2 9 8 else 0) + (if j = 44 then be z 2 9 9 else 0) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_44]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, be]
end CPhysUnit557DenseRows11Polynomial657
