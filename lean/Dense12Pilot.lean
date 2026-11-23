import Dense12Lookup
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense12
noncomputable def c0 : Fin 8 → ℚ := ![(3493/1000000 : ℚ), (19/15625 : ℚ), (-541/1000000 : ℚ), (79/500000 : ℚ), (-41/1000000 : ℚ), (1/100000 : ℚ), (-3/1000000 : ℚ), (1/1000000 : ℚ)]

noncomputable def c1 : Fin 8 → ℚ := ![(4141/500000 : ℚ), (3469/1000000 : ℚ), (-303/200000 : ℚ), (7/15625 : ℚ), (-59/500000 : ℚ), (3/100000 : ℚ), (-7/1000000 : ℚ), (1/500000 : ℚ)]

noncomputable def c2 : Fin 8 → ℚ := ![(8809/500000 : ℚ), (7391/1000000 : ℚ), (-3223/1000000 : ℚ), (19/20000 : ℚ), (-1/4000 : ℚ), (63/1000000 : ℚ), (-1/62500 : ℚ), (1/250000 : ℚ)]

noncomputable def c3 : Fin 8 → ℚ := ![(4859/250000 : ℚ), (1243/125000 : ℚ), (-2141/500000 : ℚ), (319/250000 : ℚ), (-341/1000000 : ℚ), (87/1000000 : ℚ), (-11/500000 : ℚ), (3/500000 : ℚ)]

noncomputable def c4 : Fin 8 → ℚ := ![(20653/500000 : ℚ), (21171/1000000 : ℚ), (-9099/1000000 : ℚ), (2707/1000000 : ℚ), (-361/500000 : ℚ), (37/200000 : ℚ), (-23/500000 : ℚ), (3/250000 : ℚ)]

noncomputable def c5 : Fin 8 → ℚ := ![(5487/62500 : ℚ), (1803/40000 : ℚ), (-19337/1000000 : ℚ), (359/62500 : ℚ), (-1529/1000000 : ℚ), (39/100000 : ℚ), (-49/500000 : ℚ), (3/125000 : ℚ)]

noncomputable def Rq (g : Fin 8) (r : ℕ) (l : Fin 8) (j : Fin 48) : ℚ :=
  if j.val ∈ idx g then ((((raw g).getD l.val []).getD r []).getD ((idx g).idxOf j.val) 0) else 0
noncomputable def pA (c : Fin 8 → ℚ) (z : ℝ) : ℝ :=
  ∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) * (c l : ℝ)
noncomputable def pB (c : Fin 8 → ℚ) (z : ℝ) : ℝ :=
  ∑ l : Fin 8, (2 * (l.val : ℝ) * e z ^ (l.val-1) * d z ^ (8-l.val)) * (c l : ℝ)
theorem sum8_ite_pos (w : Fin 8 → ℝ) (c : Fin 8 → ℚ) (P : Prop) [Decidable P] :
    (∑ l : Fin 8, w l * ((if P then c l else 0 : ℚ) : ℝ)) =
      if P then ∑ l : Fin 8, w l * (c l : ℝ) else 0 := by
  split_ifs <;> simp
theorem sum8_ite_neg (w : Fin 8 → ℝ) (c : Fin 8 → ℚ) (P : Prop) [Decidable P] :
    (∑ l : Fin 8, w l * ((if P then -c l else 0 : ℚ) : ℝ)) =
      if P then -(∑ l : Fin 8, w l * (c l : ℝ)) else 0 := by
  split_ifs <;> simp [Finset.sum_neg_distrib]
theorem Cj_as_Rq_12 (l : Fin 8) (j : Fin 48) : Cj l 12 j = ((Rq 2 3 l j : ℚ) : ℝ) := by
  rw [Cj_row_12]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_12 (l : Fin 8) (j : Fin 48) : Rq 2 3 l j =
      (if j = 2 then -c2 l else 0) +
      (if j = 4 then c2 l else 0) +
      (if j = 11 then c4 l else 0) +
      (if j = 12 then c5 l else 0) +
      (if j = 19 then c4 l else 0) +
      (if j = 25 then c2 l else 0) +
      (if j = 29 then c2 l else 0) +
      (if j = 34 then -c4 l else 0) +
      (if j = 39 then c5 l else 0) +
      (if j = 44 then c4 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_12 (z : ℝ) (j : Fin 48) : A48 z 12 j =
      (if j = 2 then -pA c2 z else 0) +
      (if j = 4 then pA c2 z else 0) +
      (if j = 11 then pA c4 z else 0) +
      (if j = 12 then pA c5 z else 0) +
      (if j = 19 then pA c4 z else 0) +
      (if j = 25 then pA c2 z else 0) +
      (if j = 29 then pA c2 z else 0) +
      (if j = 34 then -pA c4 z else 0) +
      (if j = 39 then pA c5 z else 0) +
      (if j = 44 then pA c4 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_12, Rq_sparse_12,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]
theorem B48_row_12 (z : ℝ) (j : Fin 48) : B48 z 12 j =
      (if j = 2 then -pB c2 z else 0) +
      (if j = 4 then pB c2 z else 0) +
      (if j = 11 then pB c4 z else 0) +
      (if j = 12 then pB c5 z else 0) +
      (if j = 19 then pB c4 z else 0) +
      (if j = 25 then pB c2 z else 0) +
      (if j = 29 then pB c2 z else 0) +
      (if j = 34 then -pB c4 z else 0) +
      (if j = 39 then pB c5 z else 0) +
      (if j = 44 then pB c4 z else 0) := by
  unfold B48 pB
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_12, Rq_sparse_12,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]
theorem correction_half_nonzero : A48 (1/2) 12 12 ≠ 0 := by
  rw [A48_row_12]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  norm_num [pA, Fin.sum_univ_succ, Fin.sum_univ_zero, c5, e, d]
theorem correction_exterior_zero (z : ℝ) : A48 z 12 0 = 0 := by
  rw [A48_row_12]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end Dense12
