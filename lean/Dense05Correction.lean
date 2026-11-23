import Dense05Data
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense05
noncomputable def Ar (u v : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := ∑ l : Fin 8, (u^l.val * v^(7-l.val)) • Cj l
noncomputable def Br (u v : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := ∑ l : Fin 8, (2*(l.val:ℝ)*u^(l.val-1)*v^(8-l.val)) • Cj l
theorem Cj_entry_sym (k : Fin 8) (i j : Fin (24+24)) : Cj k i j = Cj k j i := by
  have h : (Cj k).transpose = Cj k := CPhysUnit557ConcreteCorrection239.literal_concrete_correction_coefficients_symmetric k
  exact congrFun (congrFun h j) i
theorem Ar_entry_sym (u v : ℝ) (i j : Fin (24+24)) : Ar u v i j = Ar u v j i := by
  simp only [Ar, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Cj_entry_sym k i j]
set_option maxHeartbeats 800000 in
theorem c5_0 (j : Fin (24+24)) : Cj 0 5 j = ((![0, (3493/1000000), 0, 0, 0, (3493/1000000), 0, 0, 0, 0, (-4141/500000), 0, 0, 0, 0, (8809/500000), 0, 0, 0, 0, (4141/500000), 0, 0, 0, 0, 0, (3493/1000000), 0, (-3493/1000000), 0, 0, 0, 0, 0, 0, (-4141/500000), (-8809/500000), 0, 0, 0, 0, 0, 0, (-4141/500000), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
set_option maxHeartbeats 800000 in
theorem c5_1 (j : Fin (24+24)) : Cj 1 5 j = ((![0, (19/15625), 0, 0, 0, (19/15625), 0, 0, 0, 0, (-3469/1000000), 0, 0, 0, 0, (7391/1000000), 0, 0, 0, 0, (3469/1000000), 0, 0, 0, 0, 0, (19/15625), 0, (-19/15625), 0, 0, 0, 0, 0, 0, (-3469/1000000), (-7391/1000000), 0, 0, 0, 0, 0, 0, (-3469/1000000), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
set_option maxHeartbeats 800000 in
theorem c5_2 (j : Fin (24+24)) : Cj 2 5 j = ((![0, (-541/1000000), 0, 0, 0, (-541/1000000), 0, 0, 0, 0, (303/200000), 0, 0, 0, 0, (-3223/1000000), 0, 0, 0, 0, (-303/200000), 0, 0, 0, 0, 0, (-541/1000000), 0, (541/1000000), 0, 0, 0, 0, 0, 0, (303/200000), (3223/1000000), 0, 0, 0, 0, 0, 0, (303/200000), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
set_option maxHeartbeats 800000 in
theorem c5_3 (j : Fin (24+24)) : Cj 3 5 j = ((![0, (79/500000), 0, 0, 0, (79/500000), 0, 0, 0, 0, (-7/15625), 0, 0, 0, 0, (19/20000), 0, 0, 0, 0, (7/15625), 0, 0, 0, 0, 0, (79/500000), 0, (-79/500000), 0, 0, 0, 0, 0, 0, (-7/15625), (-19/20000), 0, 0, 0, 0, 0, 0, (-7/15625), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
set_option maxHeartbeats 800000 in
theorem c5_4 (j : Fin (24+24)) : Cj 4 5 j = ((![0, (-41/1000000), 0, 0, 0, (-41/1000000), 0, 0, 0, 0, (59/500000), 0, 0, 0, 0, (-1/4000), 0, 0, 0, 0, (-59/500000), 0, 0, 0, 0, 0, (-41/1000000), 0, (41/1000000), 0, 0, 0, 0, 0, 0, (59/500000), (1/4000), 0, 0, 0, 0, 0, 0, (59/500000), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
set_option maxHeartbeats 800000 in
theorem c5_5 (j : Fin (24+24)) : Cj 5 5 j = ((![0, (1/100000), 0, 0, 0, (1/100000), 0, 0, 0, 0, (-3/100000), 0, 0, 0, 0, (63/1000000), 0, 0, 0, 0, (3/100000), 0, 0, 0, 0, 0, (1/100000), 0, (-1/100000), 0, 0, 0, 0, 0, 0, (-3/100000), (-63/1000000), 0, 0, 0, 0, 0, 0, (-3/100000), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
set_option maxHeartbeats 800000 in
theorem c5_6 (j : Fin (24+24)) : Cj 6 5 j = ((![0, (-3/1000000), 0, 0, 0, (-3/1000000), 0, 0, 0, 0, (7/1000000), 0, 0, 0, 0, (-1/62500), 0, 0, 0, 0, (-7/1000000), 0, 0, 0, 0, 0, (-3/1000000), 0, (3/1000000), 0, 0, 0, 0, 0, 0, (7/1000000), (1/62500), 0, 0, 0, 0, 0, 0, (7/1000000), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
set_option maxHeartbeats 800000 in
theorem c5_7 (j : Fin (24+24)) : Cj 7 5 j = ((![0, (1/1000000), 0, 0, 0, (1/1000000), 0, 0, 0, 0, (-1/500000), 0, 0, 0, 0, (1/250000), 0, 0, 0, 0, (1/500000), 0, 0, 0, 0, 0, (1/1000000), 0, (-1/1000000), 0, 0, 0, 0, 0, 0, (-1/500000), (-1/250000), 0, 0, 0, 0, 0, 0, (-1/500000), 0, 0, 0, 0] j : ℚ) : ℝ) := by
  simp (config := { decide := true }) only [Cj, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.mem_cons, List.not_mem_nil, List.idxOf_cons, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, true_or, false_or, or_false, and_false, false_and, and_true, true_and, ite_false, zero_add, add_zero]
  fin_cases j <;> simp (config := { decide := true }) <;> norm_num
end Dense05
