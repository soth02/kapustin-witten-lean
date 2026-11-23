import Input3SecondDifference
open scoped BigOperators
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmOffDiagonalValues215
set_option autoImplicit false
noncomputable section
namespace Input3CollarMatrix

noncomputable def Jsize := ∑ j : Fin 3, N (Jc j)

theorem Js_nonneg : 0 ≤ Jsize := Finset.sum_nonneg fun _ _ => N_nonneg _

theorem h_bound (n : Fin 3 → ℤ) : N (Hn n) ≤ lam n*Jsize := by
  simp only [Hn,N_smul,norm_neg,Complex.norm_I,one_mul,Fin.sum_univ_three,Jsize]
  refine (N_add _ _).trans ((add_le_add_right (N_add _ _) _).trans ?_)
  simp only [N_smul,Complex.norm_real,Real.norm_eq_abs]
  have h (j : Fin 3) := mul_le_mul_of_nonneg_right (coordinate_le n j) (N_nonneg (Jc j))
  linarith [h 0,h 1,h 2]

theorem t_bound (n : Fin 3 → ℤ) (hn : n ≠ 0) : N (Tn n) ≤ Jsize := by
  have hL := GmLatticeValues213.lattice_radius n hn
  have hp : 0 < lam n := by linarith
  rw [Tn,N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  simpa only [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] using
    mul_le_mul_of_nonneg_left (h_bound n) (inv_nonneg.mpr hp.le)

noncomputable def Psize (a : ℕ) := N (Ec (a:ℤ)) + 2*Jsize*N (Ec (a:ℤ)) + N (Ec (-(a:ℤ)))

theorem ps_nonneg (a : ℕ) : 0 ≤ Psize a := by
  dsimp [Psize]
  nlinarith [N_nonneg (Ec (a:ℤ)),N_nonneg (Ec (-(a:ℤ))),mul_nonneg Js_nonneg (N_nonneg (Ec (a:ℤ)))]

theorem b_bound (n : Fin 3 → ℤ) (hn : n ≠ 0) (a : ℕ) (u v w t M : ℝ)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M) (ht : |t| ≤ M) :
    N (blk n a u v w t) ≤ M*Psize a := by
  have hA := N_nonneg (Ec (a:ℤ))
  have hAn := N_nonneg (Ec (-(a:ℤ)))
  have hM : 0 ≤ M := (abs_nonneg _).trans hu
  have htN := t_bound n hn
  have hw1 := (N_mul (Ec (a:ℤ)) (Tn n)).trans (mul_le_mul_of_nonneg_left htN hA)
  have hw2 := (N_mul (Tn n) (Ec (a:ℤ))).trans (mul_le_mul_of_nonneg_right htN hA)
  unfold blk
  refine (N_add _ _).trans ((add_le_add_right (N_add _ _) _).trans
    ((add_le_add_right (add_le_add_right (N_add _ _) _) _).trans ?_))
  simp only [N_smul,Complex.norm_real,Real.norm_eq_abs]
  dsimp [Psize]
  linarith only [mul_le_mul_of_nonneg_right hu hA, mul_le_mul hv hw1 (N_nonneg _) hM,
    mul_le_mul hw hw2 (N_nonneg _) hM,mul_le_mul_of_nonneg_right ht hAn]

noncomputable def rowSize := 1+N Ac+4*(1+Jsize)

theorem row_pos : 0 < rowSize := by dsimp [rowSize]; linarith [N_nonneg Ac,Js_nonneg]

theorem row_bound (i : Fin 5) (X : M24) (n : Fin 3 → ℤ) (y : ℝ) (hy : 0 ≤ y) (hy4 : y ≤ 4) :
    N (mult i X n y) ≤ rowSize*(1+lam n)*N X := by
  have hL : 0 ≤ lam n := Real.sqrt_nonneg _
  have hA := N_nonneg Ac
  have hJ := Js_nonneg
  have hN := N_nonneg X
  have h0 : 1 ≤ rowSize*(1+lam n) := by dsimp [rowSize]; nlinarith [mul_nonneg hA hL,mul_nonneg hJ hL]
  have h1 (j : Fin 3) : y*|xi n j| ≤ rowSize*(1+lam n) := by
    have b := mul_le_mul hy4 (coordinate_le n j) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    dsimp [rowSize]; nlinarith [mul_nonneg hA hL,mul_nonneg hJ hL]
  have h4 : N (Ac + (y:ℂ) • Hn n) ≤ rowSize*(1+lam n) := by
    refine (N_add _ _).trans ?_
    rw [N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
    have b := mul_le_mul hy4 (h_bound n) (N_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    dsimp [rowSize]; nlinarith [mul_nonneg hA hL]
  have hs (j : Fin 3) : N ((Complex.I * ((y*xi n j:ℝ):ℂ)) • X) ≤ rowSize*(1+lam n)*N X := by
    simp only [N_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_right (h1 j) hN
  fin_cases i
  · simpa [mult] using (mul_le_mul_of_nonneg_right h0 hN)
  · simpa [mult] using hs 0
  · simpa [mult] using hs 1
  · simpa [mult] using hs 2
  · simpa [mult] using (N_mul (Ac+(y:ℂ) • Hn n) X).trans (mul_le_mul_of_nonneg_right h4 hN)

end Input3CollarMatrix
