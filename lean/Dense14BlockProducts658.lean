import Dense14DiagonalProducts657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657

noncomputable def group0Index658 : Fin 8 → Fin 48 := ![0,9,14,16,27,37,41,42]

-- The projection is independent of the rational data. No entry identity is assumed.
theorem correction_block0_658 (R : Fin 8 → List (List (List ℚ)))
    (l r c : Fin 8) : correctionOf R l (group0Index658 r) (group0Index658 c) =
    (((((R 0).getD l.val []).getD r.val []).getD c.val 0 : ℚ) : ℝ) := by
  unfold correctionOf
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · fin_cases r <;> fin_cases c <;>
      norm_num [idx, group0Index658, Matrix.cons_val, List.idxOf_cons, Fin.coe_ofNat_eq_mod]
  · intro g _ hg
    have hn : (group0Index658 r).val ∉ idx g := by
      fin_cases r <;> fin_cases g <;>
        norm_num [idx, group0Index658, Matrix.cons_val, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    exact if_neg (fun h => hn h.1)
  · simp

noncomputable def blockA658 (z : ℝ) (r c : Fin 8) : ℝ :=
  ∑ l : Fin 8, e z ^ l.val * d z ^ (7-l.val) *
    (((((raw 0).getD l.val []).getD r.val []).getD c.val 0 : ℚ) : ℝ)

noncomputable def blockB658 (z : ℝ) (r c : Fin 8) : ℝ :=
  ∑ l : Fin 8, 2 * (l.val : ℝ) * e z ^ (l.val-1) * d z ^ (8-l.val) *
    (((((raw 0).getD l.val []).getD r.val []).getD c.val 0 : ℚ) : ℝ)

theorem A_block0_658 (z : ℝ) (r c : Fin 8) :
    A48 z (group0Index658 r) (group0Index658 c) = blockA658 z r c := by
  simp only [A48, blockA658, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [show Cj l (group0Index658 r) (group0Index658 c) = _ from
    correction_block0_658 raw l r c]

theorem B_block0_658 (z : ℝ) (r c : Fin 8) :
    B48 z (group0Index658 r) (group0Index658 c) = blockB658 z r c := by
  simp only [B48, blockB658, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [show Cj l (group0Index658 r) (group0Index658 c) = _ from
    correction_block0_658 raw l r c]

theorem aa_row14_group0_658 (z : ℝ) (c : Fin 8) :
    (A48 z * A48 z) 14 (group0Index658 c) =
      p14_0 z * blockA658 z 0 c + p14_9 z * blockA658 z 1 c +
      p14_14 z * blockA658 z 2 c + p14_16 z * blockA658 z 3 c +
      p14_27 z * blockA658 z 4 c + p14_37 z * blockA658 z 5 c +
      p14_41 z * blockA658 z 6 c + p14_42 z * blockA658 z 7 c := by
  rw [Matrix.mul_apply]
  conv_lhs =>
    arg 2
    ext t
    rw [a_row14 z t]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show A48 z 0 (group0Index658 c) = blockA658 z 0 c from A_block0_658 z 0 c,
    show A48 z 9 (group0Index658 c) = blockA658 z 1 c from A_block0_658 z 1 c,
    show A48 z 14 (group0Index658 c) = blockA658 z 2 c from A_block0_658 z 2 c,
    show A48 z 16 (group0Index658 c) = blockA658 z 3 c from A_block0_658 z 3 c,
    show A48 z 27 (group0Index658 c) = blockA658 z 4 c from A_block0_658 z 4 c,
    show A48 z 37 (group0Index658 c) = blockA658 z 5 c from A_block0_658 z 5 c,
    show A48 z 41 (group0Index658 c) = blockA658 z 6 c from A_block0_658 z 6 c,
    show A48 z 42 (group0Index658 c) = blockA658 z 7 c from A_block0_658 z 7 c]

theorem la_row14_group0_658 (z : ℝ) (c : Fin 8) :
    (Λ * A48 z) 14 (group0Index658 c) = blockA658 z 2 c + blockA658 z 5 c := by
  rw [Matrix.mul_apply]
  simp only [lam_14, add_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact congrArg₂ (· + ·) (A_block0_658 z 2 c) (A_block0_658 z 5 c)

theorem al_row14_658 (z : ℝ) (j : Fin 48) :
    (A48 z * Λ) 14 j =
      p14_0 z * Λ 0 j + p14_9 z * Λ 9 j + p14_14 z * Λ 14 j +
      p14_16 z * Λ 16 j + p14_27 z * Λ 27 j + p14_37 z * Λ 37 j +
      p14_41 z * Λ 41 j + p14_42 z * Λ 42 j := by
  rw [Matrix.mul_apply]
  simp only [a_row14, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem group0_first658 : group0Index658 0 = 0 := rfl
theorem group0_last658 : group0Index658 7 = 42 := rfl
theorem group0_exterior658 (r : Fin 8) : group0Index658 r ≠ 47 := by
  fin_cases r <;> norm_num [group0Index658, Matrix.cons_val, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end Dense14Structural657
