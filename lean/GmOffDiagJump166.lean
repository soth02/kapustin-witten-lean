import GmOffDiagSym159
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmOffDiagJump166
open GmOffDiagSym159

theorem exp_pair166 (v : ℝ) :
    Real.exp (-v) * (Real.cosh v + Real.sinh v) = 1 := by
  rw [Real.cosh_add_sinh, ← Real.exp_add]
  simp only [neg_add_cancel, Real.exp_zero]

theorem wronskian166 (a : ℕ) (ha : a = 1 ∨ a = 2) (v : ℝ) (hv : 0 < v) :
    Rp a v * Vm a v - Rm a v * Vp a v = -1 := by
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hb : -Real.exp (-v) * (Real.cosh v + Real.sinh v) = -1 := by
    linear_combination -(exp_pair166 v)
  rcases ha with rfl | rfl
  all_goals
    norm_num only [Rp, Rm, Vp, Vm]
    simp only [ite_true, ite_false]
    calc
      _ = -Real.exp (-v) * (Real.cosh v + Real.sinh v) := by
        field_simp only [hv0]
        <;> ring
      _ = -1 := hb

theorem lam_pos166 (n : Fin 3 → ℤ) (hn : n ≠ 0) : 0 < lam n := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have hx : xi n j ≠ 0 := by
    exact mul_ne_zero (div_ne_zero Real.pi_ne_zero (by norm_num)) (Int.cast_ne_zero.mpr hj)
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hx)
    (Finset.single_le_sum (fun k _ => sq_nonneg (xi n k)) (Finset.mem_univ j))

theorem blk_sub166 (n : Fin 3 → ℤ) (a : ℕ) (p q r s p' q' r' s' : ℝ) :
    blk n a p q r s - blk n a p' q' r' s' =
      blk n a (p-p') (q-q') (r-r') (s-s') := by
  simp only [blk, Complex.ofReal_sub, sub_smul]
  abel

theorem block_jump166 (n : Fin 3 → ℤ) (hn : n ≠ 0) (a : ℕ)
    (ha : a = 1 ∨ a = 2) (y : ℝ) (hy : 0 < y) :
    kPlusBlk n a y y - kMinusBlk n a y y = Ec (a : ℤ) + Ec (-(a : ℤ)) := by
  have hw := wronskian166 a ha (lam n * y) (mul_pos (lam_pos166 n hn) hy)
  unfold kPlusBlk kMinusBlk
  dsimp only
  rw [blk_sub166]
  have hpp : Vp a (lam n*y)*Rm a (lam n*y)-Rp a (lam n*y)*Rm a (lam n*y)*qa a (lam n) -
      (Rp a (lam n*y)*Vm a (lam n*y)-Rp a (lam n*y)*Rm a (lam n*y)*qa a (lam n)) = 1 := by
    linear_combination -hw
  have hpm : -(Vp a (lam n*y)*Rp a (lam n*y))+Rp a (lam n*y)*Rp a (lam n*y)*qa a (lam n) -
      (-(Rp a (lam n*y)*Vp a (lam n*y))+Rp a (lam n*y)*Rp a (lam n*y)*qa a (lam n)) = 0 := by
    ring
  have hmp : Vm a (lam n*y)*Rm a (lam n*y)-Rm a (lam n*y)*Rm a (lam n*y)*qa a (lam n) -
      (Rm a (lam n*y)*Vm a (lam n*y)-Rm a (lam n*y)*Rm a (lam n*y)*qa a (lam n)) = 0 := by
    ring
  have hmm : -(Vm a (lam n*y)*Rp a (lam n*y))+Rm a (lam n*y)*Rp a (lam n*y)*qa a (lam n) -
      (-(Rm a (lam n*y)*Vp a (lam n*y))+Rm a (lam n*y)*Rp a (lam n*y)*qa a (lam n)) = 1 := by
    linear_combination -hw
  rw [hpp, hpm, hmp, hmm]
  simp only [blk, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]

theorem jump166 (n : Fin 3 → ℤ) (y : ℝ) (hy : 0 < y) :
    kPlus n y y - kMinus n y y = 1 := by
  by_cases hn : n = 0
  · subst n
    exact jump159 y hy
  · rw [(branch159 n hn y y).1, (branch159 n hn y y).2]
    have hr : kPlusBlk n 1 y y + kPlusBlk n 2 y y -
        (kMinusBlk n 1 y y + kMinusBlk n 2 y y) =
        (kPlusBlk n 1 y y - kMinusBlk n 1 y y) +
        (kPlusBlk n 2 y y - kMinusBlk n 2 y y) := by abel
    rw [hr, block_jump166 n hn 1 (Or.inl rfl) y hy,
      block_jump166 n hn 2 (Or.inr rfl) y hy, ← Ec_sum]
    norm_num only [Nat.cast_one, Nat.cast_ofNat]
    abel

theorem mult_sub166 (i : Fin 5) (P Q : M24) (n : Fin 3 → ℤ) (y : ℝ) :
    mult i P n y - mult i Q n y = mult i (P-Q) n y := by
  unfold mult
  split_ifs <;> simp only [smul_sub, Matrix.mul_sub]

theorem jump_mult166 (i : Fin 5) (n : Fin 3 → ℤ) (y : ℝ) (hy : 0 < y) :
    mult i (kPlus n y y) n y - mult i (kMinus n y y) n y = mult i 1 n y := by
  rw [mult_sub166, jump166 n y hy]

end GmOffDiagJump166
