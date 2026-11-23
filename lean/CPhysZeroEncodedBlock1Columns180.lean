import CPhysZeroEncodedBlock1Reduction180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock1Matching180
open CPhysZeroFixedCorrection169Application

theorem mul_basis_4 (M : Mat24) (i : Fin 24) : (M*basis) i 4 = -M i 7 + M i 23 := by
  simp [Matrix.mul_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ]
theorem mul_basis_5 (M : Mat24) (i : Fin 24) : (M*basis) i 5 = M i 14 + M i 16 := by
  simp [Matrix.mul_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ]
theorem mul_basis_18 (M : Mat24) (i : Fin 24) : (M*basis) i 18 = M i 8 + M i 22 := by
  simp [Matrix.mul_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ]
theorem mul_basis_19 (M : Mat24) (i : Fin 24) : (M*basis) i 19 = -M i 13 + M i 17 := by
  simp [Matrix.mul_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ]

open CPhysZeroCertificateBasis163
noncomputable def XZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  NxZ (slot i) (slot j) * (if fibre i = fibre j then 1 else 0)
noncomputable def YZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  NwZ (slot i) (slot j) * (if fibre i = fibre j then 1 else 0)
noncomputable def LZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  (if slot i = slot j then 1 else 0) * adTZ (fibre i) (fibre j)
noncomputable def adXZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,0,1],![0,0,0],![-1,0,0]]
noncomputable def adYZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,-1,0],![1,0,0],![0,0,0]]
noncomputable def K2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  sgnZ ![1,0,7,6,5,4,3,2] ![1,-1,1,1,-1,1,-1,-1]
noncomputable def VxyZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  K0Z (slot i) (slot j) * adXZ (fibre i) (fibre j) +
  K1Z (slot i) (slot j) * adYZ (fibre i) (fibre j)
noncomputable def VTZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  K2Z (slot i) (slot j) * adTZ (fibre i) (fibre j)
theorem basis_cast : basis = OZ.map (Int.cast : ℤ → ℝ) := by
  unfold basis OZ
  rw [colsR_cast]
  rfl
theorem X_cast : X = XZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [X, kr, Nx_cast, XZ, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem Y_cast : Y = YZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [Y, kr, Nw_cast, YZ, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem L_cast : L = LZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [L, kr, LZ, Matrix.map_apply, Matrix.one_apply, adT_cast]
  split_ifs <;> simp
theorem adX_cast (i j : Fin 3) : adXf i j = ((adXZ i j : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [adXf, adXZ]
theorem adY_cast (i j : Fin 3) : adYf i j = ((adYZ i j : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [adYf, adYZ]
theorem K2_cast : Kmat2 = K2Z.map (Int.cast : ℤ → ℝ) := by
  unfold Kmat2 K2Z
  rw [← signed_cast]
  simp only [comp_cons, comp_nil, Int.cast_one, Int.cast_neg]
theorem Vxy_cast : CPhysZeroCurrentDerivativeClearing168.Vxy = VxyZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [CPhysZeroCurrentDerivativeClearing168.Vxy, kr, VxyZ,
    K0_cast, K1_cast, adX_cast, adY_cast]
theorem VT_cast : CPhysZeroCurrentDerivativeClearing168.VT = VTZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [CPhysZeroCurrentDerivativeClearing168.VT, kr, VTZ, K2_cast, adT_cast]

theorem primitive_0_4 (i : Fin 24) : ((Y*G)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((YZ*G2lit)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_0_5 (i : Fin 24) : ((Y*G)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by
  have hz : ∀ i : Fin 24, ((YZ*G2lit)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_0_18 (i : Fin 24) : ((Y*G)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((YZ*G2lit)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_0_19 (i : Fin 24) : ((Y*G)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0] i := by
  have hz : ∀ i : Fin 24, ((YZ*G2lit)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_1_4 (i : Fin 24) : ((X*Y*G)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*G2lit)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_1_5 (i : Fin 24) : ((X*Y*G)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*G2lit)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_1_18 (i : Fin 24) : ((X*Y*G)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*G2lit)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_1_19 (i : Fin 24) : ((X*Y*G)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*G2lit)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [G_cast]
  simp only [G2Z_eq_lit, Matrix.mul_smul, Matrix.smul_mul]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_2_4 (i : Fin 24) : ((Y*L)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((YZ*LZ)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_2_5 (i : Fin 24) : ((Y*L)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by
  have hz : ∀ i : Fin 24, ((YZ*LZ)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_2_18 (i : Fin 24) : ((Y*L)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((YZ*LZ)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_2_19 (i : Fin 24) : ((Y*L)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0] i := by
  have hz : ∀ i : Fin 24, ((YZ*LZ)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_3_4 (i : Fin 24) : ((X*Y*L)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*LZ)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_3_5 (i : Fin 24) : ((X*Y*L)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*LZ)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_3_18 (i : Fin 24) : ((X*Y*L)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*LZ)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_3_19 (i : Fin 24) : ((X*Y*L)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*YZ*LZ)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Y_cast]
  rw [L_cast]
  rw [← map_mul_cast, ← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_4_4 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((VxyZ)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_4_5 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((VxyZ)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_4_18 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((VxyZ)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_4_19 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((VxyZ)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_5_4 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*VxyZ)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_5_5 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*VxyZ)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_5_18 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*VxyZ)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_5_19 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.Vxy)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*VxyZ)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [Vxy_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_6_4 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by
  have hz : ∀ i : Fin 24, ((VTZ)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by decide +kernel
  rw [basis_cast]
  rw [VT_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_6_5 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((VTZ)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [VT_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_6_18 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by
  have hz : ∀ i : Fin 24, ((VTZ)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by decide +kernel
  rw [basis_cast]
  rw [VT_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_6_19 (i : Fin 24) : ((CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((VTZ)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [VT_cast]
  rw [← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_7_4 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*VTZ)*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [VT_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_7_5 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] i := by
  have hz : ∀ i : Fin 24, ((XZ*VTZ)*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [VT_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_7_18 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*VTZ)*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [VT_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_7_19 (i : Fin 24) : ((X*CPhysZeroCurrentDerivativeClearing168.VT)*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by
  have hz : ∀ i : Fin 24, ((XZ*VTZ)*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by decide +kernel
  rw [basis_cast]
  rw [X_cast]
  rw [VT_cast]
  rw [← map_mul_cast, ← map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_8_4 (i : Fin 24) : (((1:Mat24))*basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by
  have hz : ∀ i : Fin 24, (((1:Matrix (Fin 24) (Fin 24) ℤ))*OZ) i 4 =
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i := by decide +kernel
  simp only [Matrix.one_mul]
  rw [basis_cast]
  simp only [Matrix.one_mul] at hz
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_8_5 (i : Fin 24) : (((1:Mat24))*basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (((1:Matrix (Fin 24) (Fin 24) ℤ))*OZ) i 5 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  simp only [Matrix.one_mul]
  rw [basis_cast]
  simp only [Matrix.one_mul] at hz
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_8_18 (i : Fin 24) : (((1:Mat24))*basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by
  have hz : ∀ i : Fin 24, (((1:Matrix (Fin 24) (Fin 24) ℤ))*OZ) i 18 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by decide +kernel
  simp only [Matrix.one_mul]
  rw [basis_cast]
  simp only [Matrix.one_mul] at hz
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem primitive_8_19 (i : Fin 24) : (((1:Mat24))*basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (((1:Matrix (Fin 24) (Fin 24) ℤ))*OZ) i 19 =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  simp only [Matrix.one_mul]
  rw [basis_cast]
  simp only [Matrix.one_mul] at hz
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num
end CPhysZeroEncodedBlock1Matching180
