import Input3CollarMatrix
open GmOffDiagSym159 GmOffDiagonalValues215 Input3CollarMatrix GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarRow

theorem scaled_row (i : Fin 5) (X : M24) (n : Fin 3 → ℤ) (y : ℝ) (hy : 0≤y) :
    N (mult i X n y) ≤ rowSize*(1+lam n*y)*N X := by
  let U := lam n*y
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) hy
  have hA := N_nonneg Ac
  have hJ := Js_nonneg
  have hN := N_nonneg X
  have h0 : 1 ≤ rowSize*(1+U) := by dsimp only [rowSize]; nlinarith [mul_nonneg hA hU,mul_nonneg hJ hU]
  have h1 (j : Fin 3) : y*|xi n j| ≤ rowSize*(1+U) := by
    have H : y*|xi n j| ≤ U := by dsimp [U]; nlinarith [mul_le_mul_of_nonneg_left (coordinate_le n j) hy]
    dsimp only [rowSize]; nlinarith [mul_nonneg hA hU,mul_nonneg hJ hU]
  have h4 : N (Ac+(y:ℂ) • Hn n) ≤ rowSize*(1+U) := by
    refine (N_add _ _).trans ?_
    rw [N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
    have H : y*N (Hn n) ≤ U*Jsize := by
      dsimp [U]; nlinarith only [mul_le_mul_of_nonneg_left (h_bound n) hy]
    dsimp only [rowSize]; nlinarith [mul_nonneg hA hU,mul_nonneg hJ hU]
  have hs (j : Fin 3) : N ((Complex.I*((y*xi n j:ℝ):ℂ)) • X) ≤ rowSize*(1+U)*N X := by
    simp only [N_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_right (h1 j) hN
  fin_cases i
  · simpa [mult] using mul_le_mul_of_nonneg_right h0 hN
  · simpa [mult] using hs 0
  · simpa [mult] using hs 1
  · simpa [mult] using hs 2
  · simpa [mult] using (N_mul (Ac+(y:ℂ) • Hn n) X).trans (mul_le_mul_of_nonneg_right h4 hN)

noncomputable def K : ℝ := 384*Real.exp (1/4)

theorem absorb (U : ℝ) (hU : 0≤U) :
    (1+U)^3*Real.exp (-U/2) ≤ K*Real.exp (-U/4) := by
  have H := Real.pow_div_factorial_le_exp ((1+U)/4) (by positivity) 3
  norm_num [Nat.factorial] at H
  have h : (1+U)^3 ≤ 384*Real.exp ((1+U)/4) := by nlinarith only [H]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  dsimp [K]
  simp only [mul_assoc,←Real.exp_add]
  congr 2
  ring

end Input3UniformCollarRow
