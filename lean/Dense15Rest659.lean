import Dense15First39_659
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense15ProductsRest659
open Dense15Data656 Dense15Correction656 Dense15Modes656
theorem support_15 (z : ℝ) (t : Fin 48) : A48 z 15 t = (if t = (1 : Fin 48) then a_15_1 z else 0) + (if t = (5 : Fin 48) then a_15_5 z else 0) + (if t = (10 : Fin 48) then a_15_10 z else 0) + (if t = (15 : Fin 48) then a_15_15 z else 0) + (if t = (20 : Fin 48) then a_15_20 z else 0) + (if t = (26 : Fin 48) then a_15_26 z else 0) + (if t = (28 : Fin 48) then a_15_28 z else 0) + (if t = (35 : Fin 48) then a_15_35 z else 0) + (if t = (36 : Fin 48) then a_15_36 z else 0) + (if t = (43 : Fin 48) then a_15_43 z else 0) := by
  simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using arow_15 z t
theorem product_15 (z : ℝ) (M : Matrix (Fin 48) (Fin 48) ℝ) (j : Fin 48) :
    (A48 z * M) 15 j = a_15_1 z * M (1 : Fin 48) j + a_15_5 z * M (5 : Fin 48) j + a_15_10 z * M (10 : Fin 48) j + a_15_15 z * M (15 : Fin 48) j + a_15_20 z * M (20 : Fin 48) j + a_15_26 z * M (26 : Fin 48) j + a_15_28 z * M (28 : Fin 48) j + a_15_35 z * M (35 : Fin 48) j + a_15_36 z * M (36 : Fin 48) j + a_15_43 z * M (43 : Fin 48) j := by
  rw [Matrix.mul_apply]
  simp only [support_15, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem left_15 (z : ℝ) (j : Fin 48) : (Λ * A48 z) 15 j = A48 z 15 j := by
  have h : ∀ t : Fin 48, Λ 15 t = if t = (15 : Fin 48) then (1 : ℝ) else 0 := by
    intro t; simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using lam_15 t
  rw [Matrix.mul_apply]
  simp only [h, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end Dense15ProductsRest659
namespace Dense15RestEntries659
open Dense15Data656 Dense15Correction656 Dense15Modes656 Dense15Table656 Dense15Residual656 Dense15Products659 Dense15ProductsRest659
noncomputable def p_15_1 (z : ℝ) : ℝ := 9*d z^20*((-16 / 3 : ℝ) * (b z * (2*z)^3)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_1 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_1 z - (16*z^4*k z^2*d z^9)*(a_15_1 z + (a_15_1 z * (1 : ℝ) + a_15_26 z * (-1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_1 z + a_15_5 z * a_5_1 z + a_15_10 z * a_10_1 z + a_15_15 z * a_15_1 z + a_15_20 z * a_20_1 z + a_15_26 z * a_26_1 z + a_15_28 z * a_28_1 z + a_15_35 z * a_35_1 z + a_15_36 z * a_36_1 z + a_15_43 z * a_43_1 z)
theorem scalar_15_1 (z : ℝ) : q_15_1 z = p_15_1 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_1, a_5_1, a_10_1, a_20_1, a_26_1, a_28_1, a_35_1, a_36_1, a_43_1, b_15_1, q_15_1, p_15_1, α, δ, d, b, k, e]
  ring

theorem LA_15_1 (z : ℝ) : (Λ * A48 z) 15 1 = a_15_1 z := by
  rw [left_15, aval656_15_1]
theorem AL_15_1 (z : ℝ) : (A48 z * Λ) 15 1 = a_15_1 z * (1 : ℝ) + a_15_26 z * (-1 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_1 (z : ℝ) : (A48 z * A48 z) 15 1 = a_15_1 z * a_1_1 z + a_15_5 z * a_5_1 z + a_15_10 z * a_10_1 z + a_15_15 z * a_15_1 z + a_15_20 z * a_20_1 z + a_15_26 z * a_26_1 z + a_15_28 z * a_28_1 z + a_15_35 z * a_35_1 z + a_15_36 z * a_36_1 z + a_15_43 z * a_43_1 z := by
  rw [product_15]
  simp only [aval656_1_1, aval656_5_1, aval656_10_1, aval656_15_1, aval656_20_1, aval656_26_1, aval656_28_1, aval656_35_1, aval656_36_1, aval656_43_1]
theorem pval_15_1 (z : ℝ) : Pclear z 15 1 = p_15_1 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_1, AL_15_1, AA_15_1, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_1] <;> ring
theorem entry_15_1 (z : ℝ) : Q z 15 1 = Pclear z 15 1 := by
  rw [qval_15_1, pval_15_1, scalar_15_1]

noncomputable def p_15_5 (z : ℝ) : ℝ := 9*d z^20*((-16 / 3 : ℝ) * (b z * (2*z)^3)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_5 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_5 z - (16*z^4*k z^2*d z^9)*(a_15_5 z + (a_15_5 z * (1 : ℝ) + a_15_28 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_5 z + a_15_5 z * a_5_5 z + a_15_10 z * a_10_5 z + a_15_15 z * a_15_5 z + a_15_20 z * a_20_5 z + a_15_26 z * a_26_5 z + a_15_28 z * a_28_5 z + a_15_35 z * a_35_5 z + a_15_36 z * a_36_5 z + a_15_43 z * a_43_5 z)
theorem scalar_15_5 (z : ℝ) : q_15_5 z = p_15_5 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_5, a_5_5, a_10_5, a_20_5, a_26_5, a_28_5, a_35_5, a_36_5, a_43_5, b_15_5, q_15_5, p_15_5, α, δ, d, b, k, e]
  ring

theorem LA_15_5 (z : ℝ) : (Λ * A48 z) 15 5 = a_15_5 z := by
  rw [left_15, aval656_15_5]
theorem AL_15_5 (z : ℝ) : (A48 z * Λ) 15 5 = a_15_5 z * (1 : ℝ) + a_15_28 z * (1 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_5 (z : ℝ) : (A48 z * A48 z) 15 5 = a_15_1 z * a_1_5 z + a_15_5 z * a_5_5 z + a_15_10 z * a_10_5 z + a_15_15 z * a_15_5 z + a_15_20 z * a_20_5 z + a_15_26 z * a_26_5 z + a_15_28 z * a_28_5 z + a_15_35 z * a_35_5 z + a_15_36 z * a_36_5 z + a_15_43 z * a_43_5 z := by
  rw [product_15]
  simp only [aval656_1_5, aval656_5_5, aval656_10_5, aval656_15_5, aval656_20_5, aval656_26_5, aval656_28_5, aval656_35_5, aval656_36_5, aval656_43_5]
theorem pval_15_5 (z : ℝ) : Pclear z 15 5 = p_15_5 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_5, AL_15_5, AA_15_5, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_5] <;> ring
theorem entry_15_5 (z : ℝ) : Q z 15 5 = Pclear z 15 5 := by
  rw [qval_15_5, pval_15_5, scalar_15_5]

noncomputable def p_15_10 (z : ℝ) : ℝ := 9*d z^20*(2*b z^4 + 8*(b z^2*(2*z)^2)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_10 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_10 z - (16*z^4*k z^2*d z^9)*(a_15_10 z + (a_15_10 z * (3 / 2 : ℝ) + a_15_20 z * (-1 / 2 : ℝ) + a_15_35 z * (-1 / 2 : ℝ) + a_15_43 z * (-1 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_10 z + a_15_5 z * a_5_10 z + a_15_10 z * a_10_10 z + a_15_15 z * a_15_10 z + a_15_20 z * a_20_10 z + a_15_26 z * a_26_10 z + a_15_28 z * a_28_10 z + a_15_35 z * a_35_10 z + a_15_36 z * a_36_10 z + a_15_43 z * a_43_10 z)
theorem scalar_15_10 (z : ℝ) : q_15_10 z = p_15_10 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_10, a_5_10, a_10_10, a_20_10, a_26_10, a_28_10, a_35_10, a_36_10, a_43_10, b_15_10, q_15_10, p_15_10, α, δ, d, b, k, e]
  ring

theorem LA_15_10 (z : ℝ) : (Λ * A48 z) 15 10 = a_15_10 z := by
  rw [left_15, aval656_15_10]
theorem AL_15_10 (z : ℝ) : (A48 z * Λ) 15 10 = a_15_10 z * (3 / 2 : ℝ) + a_15_20 z * (-1 / 2 : ℝ) + a_15_35 z * (-1 / 2 : ℝ) + a_15_43 z * (-1 / 2 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_10 (z : ℝ) : (A48 z * A48 z) 15 10 = a_15_1 z * a_1_10 z + a_15_5 z * a_5_10 z + a_15_10 z * a_10_10 z + a_15_15 z * a_15_10 z + a_15_20 z * a_20_10 z + a_15_26 z * a_26_10 z + a_15_28 z * a_28_10 z + a_15_35 z * a_35_10 z + a_15_36 z * a_36_10 z + a_15_43 z * a_43_10 z := by
  rw [product_15]
  simp only [aval656_1_10, aval656_5_10, aval656_10_10, aval656_15_10, aval656_20_10, aval656_26_10, aval656_28_10, aval656_35_10, aval656_36_10, aval656_43_10]
theorem pval_15_10 (z : ℝ) : Pclear z 15 10 = p_15_10 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_10, AL_15_10, AA_15_10, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_10] <;> ring
theorem entry_15_10 (z : ℝ) : Q z 15 10 = Pclear z 15 10 := by
  rw [qval_15_10, pval_15_10, scalar_15_10]

noncomputable def p_15_20 (z : ℝ) : ℝ := 9*d z^20*(-2*b z^4 - 8*(b z^2*(2*z)^2)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_20 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_20 z - (16*z^4*k z^2*d z^9)*(a_15_20 z + (a_15_10 z * (-1 / 2 : ℝ) + a_15_20 z * (3 / 2 : ℝ) + a_15_35 z * (1 / 2 : ℝ) + a_15_43 z * (1 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_20 z + a_15_5 z * a_5_20 z + a_15_10 z * a_10_20 z + a_15_15 z * a_15_20 z + a_15_20 z * a_20_20 z + a_15_26 z * a_26_20 z + a_15_28 z * a_28_20 z + a_15_35 z * a_35_20 z + a_15_36 z * a_36_20 z + a_15_43 z * a_43_20 z)
theorem scalar_15_20 (z : ℝ) : q_15_20 z = p_15_20 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_20, a_5_20, a_10_20, a_20_20, a_26_20, a_28_20, a_35_20, a_36_20, a_43_20, b_15_20, q_15_20, p_15_20, α, δ, d, b, k, e]
  ring

theorem LA_15_20 (z : ℝ) : (Λ * A48 z) 15 20 = a_15_20 z := by
  rw [left_15, aval656_15_20]
theorem AL_15_20 (z : ℝ) : (A48 z * Λ) 15 20 = a_15_10 z * (-1 / 2 : ℝ) + a_15_20 z * (3 / 2 : ℝ) + a_15_35 z * (1 / 2 : ℝ) + a_15_43 z * (1 / 2 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_20 (z : ℝ) : (A48 z * A48 z) 15 20 = a_15_1 z * a_1_20 z + a_15_5 z * a_5_20 z + a_15_10 z * a_10_20 z + a_15_15 z * a_15_20 z + a_15_20 z * a_20_20 z + a_15_26 z * a_26_20 z + a_15_28 z * a_28_20 z + a_15_35 z * a_35_20 z + a_15_36 z * a_36_20 z + a_15_43 z * a_43_20 z := by
  rw [product_15]
  simp only [aval656_1_20, aval656_5_20, aval656_10_20, aval656_15_20, aval656_20_20, aval656_26_20, aval656_28_20, aval656_35_20, aval656_36_20, aval656_43_20]
theorem pval_15_20 (z : ℝ) : Pclear z 15 20 = p_15_20 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_20, AL_15_20, AA_15_20, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_20] <;> ring
theorem entry_15_20 (z : ℝ) : Q z 15 20 = Pclear z 15 20 := by
  rw [qval_15_20, pval_15_20, scalar_15_20]

noncomputable def p_15_26 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_26 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_26 z - (16*z^4*k z^2*d z^9)*(a_15_26 z + (a_15_1 z * (-1 : ℝ) + a_15_26 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_26 z + a_15_5 z * a_5_26 z + a_15_10 z * a_10_26 z + a_15_15 z * a_15_26 z + a_15_20 z * a_20_26 z + a_15_26 z * a_26_26 z + a_15_28 z * a_28_26 z + a_15_35 z * a_35_26 z + a_15_36 z * a_36_26 z + a_15_43 z * a_43_26 z)
theorem scalar_15_26 (z : ℝ) : q_15_26 z = p_15_26 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_26, a_5_26, a_10_26, a_20_26, a_26_26, a_28_26, a_35_26, a_36_26, a_43_26, b_15_26, q_15_26, p_15_26, α, δ, d, b, k, e]
  ring

theorem LA_15_26 (z : ℝ) : (Λ * A48 z) 15 26 = a_15_26 z := by
  rw [left_15, aval656_15_26]
theorem AL_15_26 (z : ℝ) : (A48 z * Λ) 15 26 = a_15_1 z * (-1 : ℝ) + a_15_26 z * (1 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_26 (z : ℝ) : (A48 z * A48 z) 15 26 = a_15_1 z * a_1_26 z + a_15_5 z * a_5_26 z + a_15_10 z * a_10_26 z + a_15_15 z * a_15_26 z + a_15_20 z * a_20_26 z + a_15_26 z * a_26_26 z + a_15_28 z * a_28_26 z + a_15_35 z * a_35_26 z + a_15_36 z * a_36_26 z + a_15_43 z * a_43_26 z := by
  rw [product_15]
  simp only [aval656_1_26, aval656_5_26, aval656_10_26, aval656_15_26, aval656_20_26, aval656_26_26, aval656_28_26, aval656_35_26, aval656_36_26, aval656_43_26]
theorem pval_15_26 (z : ℝ) : Pclear z 15 26 = p_15_26 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_26, AL_15_26, AA_15_26, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_26] <;> ring
theorem entry_15_26 (z : ℝ) : Q z 15 26 = Pclear z 15 26 := by
  rw [qval_15_26, pval_15_26, scalar_15_26]

noncomputable def p_15_28 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_28 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_28 z - (16*z^4*k z^2*d z^9)*(a_15_28 z + (a_15_5 z * (1 : ℝ) + a_15_28 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_28 z + a_15_5 z * a_5_28 z + a_15_10 z * a_10_28 z + a_15_15 z * a_15_28 z + a_15_20 z * a_20_28 z + a_15_26 z * a_26_28 z + a_15_28 z * a_28_28 z + a_15_35 z * a_35_28 z + a_15_36 z * a_36_28 z + a_15_43 z * a_43_28 z)
theorem scalar_15_28 (z : ℝ) : q_15_28 z = p_15_28 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_28, a_5_28, a_10_28, a_20_28, a_26_28, a_28_28, a_35_28, a_36_28, a_43_28, b_15_28, q_15_28, p_15_28, α, δ, d, b, k, e]
  ring

theorem LA_15_28 (z : ℝ) : (Λ * A48 z) 15 28 = a_15_28 z := by
  rw [left_15, aval656_15_28]
theorem AL_15_28 (z : ℝ) : (A48 z * Λ) 15 28 = a_15_5 z * (1 : ℝ) + a_15_28 z * (1 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_28 (z : ℝ) : (A48 z * A48 z) 15 28 = a_15_1 z * a_1_28 z + a_15_5 z * a_5_28 z + a_15_10 z * a_10_28 z + a_15_15 z * a_15_28 z + a_15_20 z * a_20_28 z + a_15_26 z * a_26_28 z + a_15_28 z * a_28_28 z + a_15_35 z * a_35_28 z + a_15_36 z * a_36_28 z + a_15_43 z * a_43_28 z := by
  rw [product_15]
  simp only [aval656_1_28, aval656_5_28, aval656_10_28, aval656_15_28, aval656_20_28, aval656_26_28, aval656_28_28, aval656_35_28, aval656_36_28, aval656_43_28]
theorem pval_15_28 (z : ℝ) : Pclear z 15 28 = p_15_28 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_28, AL_15_28, AA_15_28, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_28] <;> ring
theorem entry_15_28 (z : ℝ) : Q z 15 28 = Pclear z 15 28 := by
  rw [qval_15_28, pval_15_28, scalar_15_28]

noncomputable def p_15_35 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_35 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_35 z - (16*z^4*k z^2*d z^9)*(a_15_35 z + (a_15_10 z * (-1 / 2 : ℝ) + a_15_20 z * (1 / 2 : ℝ) + a_15_35 z * (3 / 2 : ℝ) + a_15_43 z * (1 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_35 z + a_15_5 z * a_5_35 z + a_15_10 z * a_10_35 z + a_15_15 z * a_15_35 z + a_15_20 z * a_20_35 z + a_15_26 z * a_26_35 z + a_15_28 z * a_28_35 z + a_15_35 z * a_35_35 z + a_15_36 z * a_36_35 z + a_15_43 z * a_43_35 z)
theorem scalar_15_35 (z : ℝ) : q_15_35 z = p_15_35 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_35, a_5_35, a_10_35, a_20_35, a_26_35, a_28_35, a_35_35, a_36_35, a_43_35, b_15_35, q_15_35, p_15_35, α, δ, d, b, k, e]
  ring

theorem LA_15_35 (z : ℝ) : (Λ * A48 z) 15 35 = a_15_35 z := by
  rw [left_15, aval656_15_35]
theorem AL_15_35 (z : ℝ) : (A48 z * Λ) 15 35 = a_15_10 z * (-1 / 2 : ℝ) + a_15_20 z * (1 / 2 : ℝ) + a_15_35 z * (3 / 2 : ℝ) + a_15_43 z * (1 / 2 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_35 (z : ℝ) : (A48 z * A48 z) 15 35 = a_15_1 z * a_1_35 z + a_15_5 z * a_5_35 z + a_15_10 z * a_10_35 z + a_15_15 z * a_15_35 z + a_15_20 z * a_20_35 z + a_15_26 z * a_26_35 z + a_15_28 z * a_28_35 z + a_15_35 z * a_35_35 z + a_15_36 z * a_36_35 z + a_15_43 z * a_43_35 z := by
  rw [product_15]
  simp only [aval656_1_35, aval656_5_35, aval656_10_35, aval656_15_35, aval656_20_35, aval656_26_35, aval656_28_35, aval656_35_35, aval656_36_35, aval656_43_35]
theorem pval_15_35 (z : ℝ) : Pclear z 15 35 = p_15_35 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_35, AL_15_35, AA_15_35, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_35] <;> ring
theorem entry_15_35 (z : ℝ) : Q z 15 35 = Pclear z 15 35 := by
  rw [qval_15_35, pval_15_35, scalar_15_35]

noncomputable def p_15_36 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_36 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_36 z - (16*z^4*k z^2*d z^9)*(a_15_36 z + (a_15_36 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_36 z + a_15_5 z * a_5_36 z + a_15_10 z * a_10_36 z + a_15_15 z * a_15_36 z + a_15_20 z * a_20_36 z + a_15_26 z * a_26_36 z + a_15_28 z * a_28_36 z + a_15_35 z * a_35_36 z + a_15_36 z * a_36_36 z + a_15_43 z * a_43_36 z)
theorem scalar_15_36 (z : ℝ) : q_15_36 z = p_15_36 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_36, a_5_36, a_10_36, a_20_36, a_26_36, a_28_36, a_35_36, a_36_36, a_43_36, b_15_36, q_15_36, p_15_36, α, δ, d, b, k, e]
  ring

theorem LA_15_36 (z : ℝ) : (Λ * A48 z) 15 36 = a_15_36 z := by
  rw [left_15, aval656_15_36]
theorem AL_15_36 (z : ℝ) : (A48 z * Λ) 15 36 = a_15_36 z * (1 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_36 (z : ℝ) : (A48 z * A48 z) 15 36 = a_15_1 z * a_1_36 z + a_15_5 z * a_5_36 z + a_15_10 z * a_10_36 z + a_15_15 z * a_15_36 z + a_15_20 z * a_20_36 z + a_15_26 z * a_26_36 z + a_15_28 z * a_28_36 z + a_15_35 z * a_35_36 z + a_15_36 z * a_36_36 z + a_15_43 z * a_43_36 z := by
  rw [product_15]
  simp only [aval656_1_36, aval656_5_36, aval656_10_36, aval656_15_36, aval656_20_36, aval656_26_36, aval656_28_36, aval656_35_36, aval656_36_36, aval656_43_36]
theorem pval_15_36 (z : ℝ) : Pclear z 15 36 = p_15_36 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_36, AL_15_36, AA_15_36, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_36] <;> ring
theorem entry_15_36 (z : ℝ) : Q z 15 36 = Pclear z 15 36 := by
  rw [qval_15_36, pval_15_36, scalar_15_36]

noncomputable def p_15_43 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_15_43 z + (8*z^3*b z^2*k z^2*d z^8)*b_15_43 z - (16*z^4*k z^2*d z^9)*(a_15_43 z + (a_15_10 z * (-1 / 2 : ℝ) + a_15_20 z * (1 / 2 : ℝ) + a_15_35 z * (1 / 2 : ℝ) + a_15_43 z * (3 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_15_1 z * a_1_43 z + a_15_5 z * a_5_43 z + a_15_10 z * a_10_43 z + a_15_15 z * a_15_43 z + a_15_20 z * a_20_43 z + a_15_26 z * a_26_43 z + a_15_28 z * a_28_43 z + a_15_35 z * a_35_43 z + a_15_36 z * a_36_43 z + a_15_43 z * a_43_43 z)
theorem scalar_15_43 (z : ℝ) : q_15_43 z = p_15_43 z := by
  simp only [a_15_1, a_15_5, a_15_10, a_15_15, a_15_20, a_15_26, a_15_28, a_15_35, a_15_36, a_15_43, a_1_43, a_5_43, a_10_43, a_20_43, a_26_43, a_28_43, a_35_43, a_36_43, a_43_43, b_15_43, q_15_43, p_15_43, α, δ, d, b, k, e]
  ring

theorem LA_15_43 (z : ℝ) : (Λ * A48 z) 15 43 = a_15_43 z := by
  rw [left_15, aval656_15_43]
theorem AL_15_43 (z : ℝ) : (A48 z * Λ) 15 43 = a_15_10 z * (-1 / 2 : ℝ) + a_15_20 z * (1 / 2 : ℝ) + a_15_35 z * (1 / 2 : ℝ) + a_15_43 z * (3 / 2 : ℝ) := by
  rw [product_15]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.coe_ofNat_eq_mod]
theorem AA_15_43 (z : ℝ) : (A48 z * A48 z) 15 43 = a_15_1 z * a_1_43 z + a_15_5 z * a_5_43 z + a_15_10 z * a_10_43 z + a_15_15 z * a_15_43 z + a_15_20 z * a_20_43 z + a_15_26 z * a_26_43 z + a_15_28 z * a_28_43 z + a_15_35 z * a_35_43 z + a_15_36 z * a_36_43 z + a_15_43 z * a_43_43 z := by
  rw [product_15]
  simp only [aval656_1_43, aval656_5_43, aval656_10_43, aval656_15_43, aval656_20_43, aval656_26_43, aval656_28_43, aval656_35_43, aval656_36_43, aval656_43_43]
theorem pval_15_43 (z : ℝ) : Pclear z 15 43 = p_15_43 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_15, glrow_15, llrow_15, msrow_15, lam_15, LA_15_43, AL_15_43, AA_15_43, arow_15, brow_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_15_43] <;> ring
theorem entry_15_43 (z : ℝ) : Q z 15 43 = Pclear z 15 43 := by
  rw [qval_15_43, pval_15_43, scalar_15_43]

noncomputable def p_39_2 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_2 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_2 z - (16*z^4*k z^2*d z^9)*(a_39_2 z + (a_39_2 z * (1 : ℝ) + a_39_25 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_2 z + a_39_4 z * a_4_2 z + a_39_11 z * a_11_2 z + a_39_12 z * a_12_2 z + a_39_19 z * a_19_2 z + a_39_25 z * a_25_2 z + a_39_29 z * a_29_2 z + a_39_34 z * a_34_2 z + a_39_39 z * a_39_2 z + a_39_44 z * a_44_2 z)
theorem scalar_39_2 (z : ℝ) : q_39_2 z = p_39_2 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_2, a_4_2, a_11_2, a_12_2, a_19_2, a_25_2, a_29_2, a_34_2, a_44_2, b_39_2, q_39_2, p_39_2, α, δ, d, b, k, e]
  ring

theorem LA_39_2 (z : ℝ) : (Λ * A48 z) 39 2 = a_39_2 z := by
  rw [left_39, aval656_39_2]
theorem AL_39_2 (z : ℝ) : (A48 z * Λ) 39 2 = a_39_2 z * (1 : ℝ) + a_39_25 z * (1 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_2 (z : ℝ) : (A48 z * A48 z) 39 2 = a_39_2 z * a_2_2 z + a_39_4 z * a_4_2 z + a_39_11 z * a_11_2 z + a_39_12 z * a_12_2 z + a_39_19 z * a_19_2 z + a_39_25 z * a_25_2 z + a_39_29 z * a_29_2 z + a_39_34 z * a_34_2 z + a_39_39 z * a_39_2 z + a_39_44 z * a_44_2 z := by
  rw [product_39]
  simp only [aval656_2_2, aval656_4_2, aval656_11_2, aval656_12_2, aval656_19_2, aval656_25_2, aval656_29_2, aval656_34_2, aval656_39_2, aval656_44_2]
theorem pval_39_2 (z : ℝ) : Pclear z 39 2 = p_39_2 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_2, AL_39_2, AA_39_2, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_2] <;> ring
theorem entry_39_2 (z : ℝ) : Q z 39 2 = Pclear z 39 2 := by
  rw [qval_39_2, pval_39_2, scalar_39_2]

noncomputable def p_39_4 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_4 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_4 z - (16*z^4*k z^2*d z^9)*(a_39_4 z + (a_39_4 z * (1 : ℝ) + a_39_29 z * (-1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_4 z + a_39_4 z * a_4_4 z + a_39_11 z * a_11_4 z + a_39_12 z * a_12_4 z + a_39_19 z * a_19_4 z + a_39_25 z * a_25_4 z + a_39_29 z * a_29_4 z + a_39_34 z * a_34_4 z + a_39_39 z * a_39_4 z + a_39_44 z * a_44_4 z)
theorem scalar_39_4 (z : ℝ) : q_39_4 z = p_39_4 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_4, a_4_4, a_11_4, a_12_4, a_19_4, a_25_4, a_29_4, a_34_4, a_44_4, b_39_4, q_39_4, p_39_4, α, δ, d, b, k, e]
  ring

theorem LA_39_4 (z : ℝ) : (Λ * A48 z) 39 4 = a_39_4 z := by
  rw [left_39, aval656_39_4]
theorem AL_39_4 (z : ℝ) : (A48 z * Λ) 39 4 = a_39_4 z * (1 : ℝ) + a_39_29 z * (-1 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_4 (z : ℝ) : (A48 z * A48 z) 39 4 = a_39_2 z * a_2_4 z + a_39_4 z * a_4_4 z + a_39_11 z * a_11_4 z + a_39_12 z * a_12_4 z + a_39_19 z * a_19_4 z + a_39_25 z * a_25_4 z + a_39_29 z * a_29_4 z + a_39_34 z * a_34_4 z + a_39_39 z * a_39_4 z + a_39_44 z * a_44_4 z := by
  rw [product_39]
  simp only [aval656_2_4, aval656_4_4, aval656_11_4, aval656_12_4, aval656_19_4, aval656_25_4, aval656_29_4, aval656_34_4, aval656_39_4, aval656_44_4]
theorem pval_39_4 (z : ℝ) : Pclear z 39 4 = p_39_4 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_4, AL_39_4, AA_39_4, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_4] <;> ring
theorem entry_39_4 (z : ℝ) : Q z 39 4 = Pclear z 39 4 := by
  rw [qval_39_4, pval_39_4, scalar_39_4]

noncomputable def p_39_11 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_11 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_11 z - (16*z^4*k z^2*d z^9)*(a_39_11 z + (a_39_11 z * (3 / 2 : ℝ) + a_39_19 z * (1 / 2 : ℝ) + a_39_34 z * (1 / 2 : ℝ) + a_39_44 z * (-1 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_11 z + a_39_4 z * a_4_11 z + a_39_11 z * a_11_11 z + a_39_12 z * a_12_11 z + a_39_19 z * a_19_11 z + a_39_25 z * a_25_11 z + a_39_29 z * a_29_11 z + a_39_34 z * a_34_11 z + a_39_39 z * a_39_11 z + a_39_44 z * a_44_11 z)
theorem scalar_39_11 (z : ℝ) : q_39_11 z = p_39_11 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_11, a_4_11, a_11_11, a_12_11, a_19_11, a_25_11, a_29_11, a_34_11, a_44_11, b_39_11, q_39_11, p_39_11, α, δ, d, b, k, e]
  ring

theorem LA_39_11 (z : ℝ) : (Λ * A48 z) 39 11 = a_39_11 z := by
  rw [left_39, aval656_39_11]
theorem AL_39_11 (z : ℝ) : (A48 z * Λ) 39 11 = a_39_11 z * (3 / 2 : ℝ) + a_39_19 z * (1 / 2 : ℝ) + a_39_34 z * (1 / 2 : ℝ) + a_39_44 z * (-1 / 2 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_11 (z : ℝ) : (A48 z * A48 z) 39 11 = a_39_2 z * a_2_11 z + a_39_4 z * a_4_11 z + a_39_11 z * a_11_11 z + a_39_12 z * a_12_11 z + a_39_19 z * a_19_11 z + a_39_25 z * a_25_11 z + a_39_29 z * a_29_11 z + a_39_34 z * a_34_11 z + a_39_39 z * a_39_11 z + a_39_44 z * a_44_11 z := by
  rw [product_39]
  simp only [aval656_2_11, aval656_4_11, aval656_11_11, aval656_12_11, aval656_19_11, aval656_25_11, aval656_29_11, aval656_34_11, aval656_39_11, aval656_44_11]
theorem pval_39_11 (z : ℝ) : Pclear z 39 11 = p_39_11 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_11, AL_39_11, AA_39_11, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_11] <;> ring
theorem entry_39_11 (z : ℝ) : Q z 39 11 = Pclear z 39 11 := by
  rw [qval_39_11, pval_39_11, scalar_39_11]

noncomputable def p_39_12 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_12 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_12 z - (16*z^4*k z^2*d z^9)*(a_39_12 z + (a_39_12 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_12 z + a_39_4 z * a_4_12 z + a_39_11 z * a_11_12 z + a_39_12 z * a_12_12 z + a_39_19 z * a_19_12 z + a_39_25 z * a_25_12 z + a_39_29 z * a_29_12 z + a_39_34 z * a_34_12 z + a_39_39 z * a_39_12 z + a_39_44 z * a_44_12 z)
theorem scalar_39_12 (z : ℝ) : q_39_12 z = p_39_12 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_12, a_4_12, a_11_12, a_12_12, a_19_12, a_25_12, a_29_12, a_34_12, a_44_12, b_39_12, q_39_12, p_39_12, α, δ, d, b, k, e]
  ring

theorem LA_39_12 (z : ℝ) : (Λ * A48 z) 39 12 = a_39_12 z := by
  rw [left_39, aval656_39_12]
theorem AL_39_12 (z : ℝ) : (A48 z * Λ) 39 12 = a_39_12 z * (1 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_12 (z : ℝ) : (A48 z * A48 z) 39 12 = a_39_2 z * a_2_12 z + a_39_4 z * a_4_12 z + a_39_11 z * a_11_12 z + a_39_12 z * a_12_12 z + a_39_19 z * a_19_12 z + a_39_25 z * a_25_12 z + a_39_29 z * a_29_12 z + a_39_34 z * a_34_12 z + a_39_39 z * a_39_12 z + a_39_44 z * a_44_12 z := by
  rw [product_39]
  simp only [aval656_2_12, aval656_4_12, aval656_11_12, aval656_12_12, aval656_19_12, aval656_25_12, aval656_29_12, aval656_34_12, aval656_39_12, aval656_44_12]
theorem pval_39_12 (z : ℝ) : Pclear z 39 12 = p_39_12 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_12, AL_39_12, AA_39_12, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_12] <;> ring
theorem entry_39_12 (z : ℝ) : Q z 39 12 = Pclear z 39 12 := by
  rw [qval_39_12, pval_39_12, scalar_39_12]

noncomputable def p_39_19 (z : ℝ) : ℝ := 9*d z^20*(0) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_19 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_19 z - (16*z^4*k z^2*d z^9)*(a_39_19 z + (a_39_11 z * (1 / 2 : ℝ) + a_39_19 z * (3 / 2 : ℝ) + a_39_34 z * (1 / 2 : ℝ) + a_39_44 z * (-1 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_19 z + a_39_4 z * a_4_19 z + a_39_11 z * a_11_19 z + a_39_12 z * a_12_19 z + a_39_19 z * a_19_19 z + a_39_25 z * a_25_19 z + a_39_29 z * a_29_19 z + a_39_34 z * a_34_19 z + a_39_39 z * a_39_19 z + a_39_44 z * a_44_19 z)
theorem scalar_39_19 (z : ℝ) : q_39_19 z = p_39_19 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_19, a_4_19, a_11_19, a_12_19, a_19_19, a_25_19, a_29_19, a_34_19, a_44_19, b_39_19, q_39_19, p_39_19, α, δ, d, b, k, e]
  ring

theorem LA_39_19 (z : ℝ) : (Λ * A48 z) 39 19 = a_39_19 z := by
  rw [left_39, aval656_39_19]
theorem AL_39_19 (z : ℝ) : (A48 z * Λ) 39 19 = a_39_11 z * (1 / 2 : ℝ) + a_39_19 z * (3 / 2 : ℝ) + a_39_34 z * (1 / 2 : ℝ) + a_39_44 z * (-1 / 2 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_19 (z : ℝ) : (A48 z * A48 z) 39 19 = a_39_2 z * a_2_19 z + a_39_4 z * a_4_19 z + a_39_11 z * a_11_19 z + a_39_12 z * a_12_19 z + a_39_19 z * a_19_19 z + a_39_25 z * a_25_19 z + a_39_29 z * a_29_19 z + a_39_34 z * a_34_19 z + a_39_39 z * a_39_19 z + a_39_44 z * a_44_19 z := by
  rw [product_39]
  simp only [aval656_2_19, aval656_4_19, aval656_11_19, aval656_12_19, aval656_19_19, aval656_25_19, aval656_29_19, aval656_34_19, aval656_39_19, aval656_44_19]
theorem pval_39_19 (z : ℝ) : Pclear z 39 19 = p_39_19 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_19, AL_39_19, AA_39_19, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_19] <;> ring
theorem entry_39_19 (z : ℝ) : Q z 39 19 = Pclear z 39 19 := by
  rw [qval_39_19, pval_39_19, scalar_39_19]

noncomputable def p_39_25 (z : ℝ) : ℝ := 9*d z^20*((-16 / 3 : ℝ) * (b z * (2*z)^3)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_25 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_25 z - (16*z^4*k z^2*d z^9)*(a_39_25 z + (a_39_2 z * (1 : ℝ) + a_39_25 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_25 z + a_39_4 z * a_4_25 z + a_39_11 z * a_11_25 z + a_39_12 z * a_12_25 z + a_39_19 z * a_19_25 z + a_39_25 z * a_25_25 z + a_39_29 z * a_29_25 z + a_39_34 z * a_34_25 z + a_39_39 z * a_39_25 z + a_39_44 z * a_44_25 z)
theorem scalar_39_25 (z : ℝ) : q_39_25 z = p_39_25 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_25, a_4_25, a_11_25, a_12_25, a_19_25, a_25_25, a_29_25, a_34_25, a_44_25, b_39_25, q_39_25, p_39_25, α, δ, d, b, k, e]
  ring

theorem LA_39_25 (z : ℝ) : (Λ * A48 z) 39 25 = a_39_25 z := by
  rw [left_39, aval656_39_25]
theorem AL_39_25 (z : ℝ) : (A48 z * Λ) 39 25 = a_39_2 z * (1 : ℝ) + a_39_25 z * (1 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_25 (z : ℝ) : (A48 z * A48 z) 39 25 = a_39_2 z * a_2_25 z + a_39_4 z * a_4_25 z + a_39_11 z * a_11_25 z + a_39_12 z * a_12_25 z + a_39_19 z * a_19_25 z + a_39_25 z * a_25_25 z + a_39_29 z * a_29_25 z + a_39_34 z * a_34_25 z + a_39_39 z * a_39_25 z + a_39_44 z * a_44_25 z := by
  rw [product_39]
  simp only [aval656_2_25, aval656_4_25, aval656_11_25, aval656_12_25, aval656_19_25, aval656_25_25, aval656_29_25, aval656_34_25, aval656_39_25, aval656_44_25]
theorem pval_39_25 (z : ℝ) : Pclear z 39 25 = p_39_25 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_25, AL_39_25, AA_39_25, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_25] <;> ring
theorem entry_39_25 (z : ℝ) : Q z 39 25 = Pclear z 39 25 := by
  rw [qval_39_25, pval_39_25, scalar_39_25]

noncomputable def p_39_29 (z : ℝ) : ℝ := 9*d z^20*((-16 / 3 : ℝ) * (b z * (2*z)^3)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_29 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_29 z - (16*z^4*k z^2*d z^9)*(a_39_29 z + (a_39_4 z * (-1 : ℝ) + a_39_29 z * (1 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_29 z + a_39_4 z * a_4_29 z + a_39_11 z * a_11_29 z + a_39_12 z * a_12_29 z + a_39_19 z * a_19_29 z + a_39_25 z * a_25_29 z + a_39_29 z * a_29_29 z + a_39_34 z * a_34_29 z + a_39_39 z * a_39_29 z + a_39_44 z * a_44_29 z)
theorem scalar_39_29 (z : ℝ) : q_39_29 z = p_39_29 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_29, a_4_29, a_11_29, a_12_29, a_19_29, a_25_29, a_29_29, a_34_29, a_44_29, b_39_29, q_39_29, p_39_29, α, δ, d, b, k, e]
  ring

theorem LA_39_29 (z : ℝ) : (Λ * A48 z) 39 29 = a_39_29 z := by
  rw [left_39, aval656_39_29]
theorem AL_39_29 (z : ℝ) : (A48 z * Λ) 39 29 = a_39_4 z * (-1 : ℝ) + a_39_29 z * (1 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_29 (z : ℝ) : (A48 z * A48 z) 39 29 = a_39_2 z * a_2_29 z + a_39_4 z * a_4_29 z + a_39_11 z * a_11_29 z + a_39_12 z * a_12_29 z + a_39_19 z * a_19_29 z + a_39_25 z * a_25_29 z + a_39_29 z * a_29_29 z + a_39_34 z * a_34_29 z + a_39_39 z * a_39_29 z + a_39_44 z * a_44_29 z := by
  rw [product_39]
  simp only [aval656_2_29, aval656_4_29, aval656_11_29, aval656_12_29, aval656_19_29, aval656_25_29, aval656_29_29, aval656_34_29, aval656_39_29, aval656_44_29]
theorem pval_39_29 (z : ℝ) : Pclear z 39 29 = p_39_29 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_29, AL_39_29, AA_39_29, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_29] <;> ring
theorem entry_39_29 (z : ℝ) : Q z 39 29 = Pclear z 39 29 := by
  rw [qval_39_29, pval_39_29, scalar_39_29]

noncomputable def p_39_34 (z : ℝ) : ℝ := 9*d z^20*(2*b z^4 + 8*(b z^2*(2*z)^2)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_34 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_34 z - (16*z^4*k z^2*d z^9)*(a_39_34 z + (a_39_11 z * (1 / 2 : ℝ) + a_39_19 z * (1 / 2 : ℝ) + a_39_34 z * (3 / 2 : ℝ) + a_39_44 z * (-1 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_34 z + a_39_4 z * a_4_34 z + a_39_11 z * a_11_34 z + a_39_12 z * a_12_34 z + a_39_19 z * a_19_34 z + a_39_25 z * a_25_34 z + a_39_29 z * a_29_34 z + a_39_34 z * a_34_34 z + a_39_39 z * a_39_34 z + a_39_44 z * a_44_34 z)
theorem scalar_39_34 (z : ℝ) : q_39_34 z = p_39_34 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_34, a_4_34, a_11_34, a_12_34, a_19_34, a_25_34, a_29_34, a_34_34, a_44_34, b_39_34, q_39_34, p_39_34, α, δ, d, b, k, e]
  ring

theorem LA_39_34 (z : ℝ) : (Λ * A48 z) 39 34 = a_39_34 z := by
  rw [left_39, aval656_39_34]
theorem AL_39_34 (z : ℝ) : (A48 z * Λ) 39 34 = a_39_11 z * (1 / 2 : ℝ) + a_39_19 z * (1 / 2 : ℝ) + a_39_34 z * (3 / 2 : ℝ) + a_39_44 z * (-1 / 2 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_34 (z : ℝ) : (A48 z * A48 z) 39 34 = a_39_2 z * a_2_34 z + a_39_4 z * a_4_34 z + a_39_11 z * a_11_34 z + a_39_12 z * a_12_34 z + a_39_19 z * a_19_34 z + a_39_25 z * a_25_34 z + a_39_29 z * a_29_34 z + a_39_34 z * a_34_34 z + a_39_39 z * a_39_34 z + a_39_44 z * a_44_34 z := by
  rw [product_39]
  simp only [aval656_2_34, aval656_4_34, aval656_11_34, aval656_12_34, aval656_19_34, aval656_25_34, aval656_29_34, aval656_34_34, aval656_39_34, aval656_44_34]
theorem pval_39_34 (z : ℝ) : Pclear z 39 34 = p_39_34 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_34, AL_39_34, AA_39_34, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_34] <;> ring
theorem entry_39_34 (z : ℝ) : Q z 39 34 = Pclear z 39 34 := by
  rw [qval_39_34, pval_39_34, scalar_39_34]

noncomputable def p_39_44 (z : ℝ) : ℝ := 9*d z^20*(-2*b z^4 - 8*(b z^2*(2*z)^2)) + (4*α*z^2*k z^2*d z^18)*4*0 + ((α/4-δ)*k z^2*d z^20)*0 + (4*z^2*k z^2*d z^9*(2*d z^2-16*z^2))*a_39_44 z + (8*z^3*b z^2*k z^2*d z^8)*b_39_44 z - (16*z^4*k z^2*d z^9)*(a_39_44 z + (a_39_11 z * (-1 / 2 : ℝ) + a_39_19 z * (-1 / 2 : ℝ) + a_39_34 z * (-1 / 2 : ℝ) + a_39_44 z * (3 / 2 : ℝ))) - (16*z^4*b z^2*k z^2/α)*(a_39_2 z * a_2_44 z + a_39_4 z * a_4_44 z + a_39_11 z * a_11_44 z + a_39_12 z * a_12_44 z + a_39_19 z * a_19_44 z + a_39_25 z * a_25_44 z + a_39_29 z * a_29_44 z + a_39_34 z * a_34_44 z + a_39_39 z * a_39_44 z + a_39_44 z * a_44_44 z)
theorem scalar_39_44 (z : ℝ) : q_39_44 z = p_39_44 z := by
  simp only [a_39_2, a_39_4, a_39_11, a_39_12, a_39_19, a_39_25, a_39_29, a_39_34, a_39_39, a_39_44, a_2_44, a_4_44, a_11_44, a_12_44, a_19_44, a_25_44, a_29_44, a_34_44, a_44_44, b_39_44, q_39_44, p_39_44, α, δ, d, b, k, e]
  ring

theorem LA_39_44 (z : ℝ) : (Λ * A48 z) 39 44 = a_39_44 z := by
  rw [left_39, aval656_39_44]
theorem AL_39_44 (z : ℝ) : (A48 z * Λ) 39 44 = a_39_11 z * (-1 / 2 : ℝ) + a_39_19 z * (-1 / 2 : ℝ) + a_39_34 z * (-1 / 2 : ℝ) + a_39_44 z * (3 / 2 : ℝ) := by
  rw [product_39]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.coe_ofNat_eq_mod]
theorem AA_39_44 (z : ℝ) : (A48 z * A48 z) 39 44 = a_39_2 z * a_2_44 z + a_39_4 z * a_4_44 z + a_39_11 z * a_11_44 z + a_39_12 z * a_12_44 z + a_39_19 z * a_19_44 z + a_39_25 z * a_25_44 z + a_39_29 z * a_29_44 z + a_39_34 z * a_34_44 z + a_39_39 z * a_39_44 z + a_39_44 z * a_44_44 z := by
  rw [product_39]
  simp only [aval656_2_44, aval656_4_44, aval656_11_44, aval656_12_44, aval656_19_44, aval656_25_44, aval656_29_44, aval656_34_44, aval656_39_44, aval656_44_44]
theorem pval_39_44 (z : ℝ) : Pclear z 39 44 = p_39_44 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nrow_39, glrow_39, llrow_39, msrow_39, lam_39, LA_39_44, AL_39_44, AA_39_44, arow_39, brow_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, p_39_44] <;> ring
theorem entry_39_44 (z : ℝ) : Q z 39 44 = Pclear z 39 44 := by
  rw [qval_39_44, pval_39_44, scalar_39_44]

end Dense15RestEntries659
