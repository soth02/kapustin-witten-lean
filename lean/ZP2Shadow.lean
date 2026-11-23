import CPhysZeroCurrentDerivativeClearing168
import CPhysZeroCertificateBasis163
import CPhysZeroFixedCorrection169Application
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace ZP2Shadow
open CPhysZeroCertificateBasis163
noncomputable def krZ (B : Matrix (Fin 8) (Fin 8) ℤ)
    (D : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => B (slot i) (slot j) * D (fibre i) (fibre j)
noncomputable def XZ := krZ NxZ 1
noncomputable def YZ := krZ NwZ 1
noncomputable def LZ := krZ 1 adTZ
noncomputable def adXZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,0,1],![0,0,0],![-1,0,0]]
noncomputable def adYZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,-1,0],![1,0,0],![0,0,0]]
noncomputable def K2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  sgnZ ![1,0,7,6,5,4,3,2] ![1,-1,1,1,-1,1,-1,-1]
noncomputable def VxyZ := krZ K0Z adXZ + krZ K1Z adYZ
noncomputable def VTZ := krZ K2Z adTZ

theorem kr_cast (B : Matrix (Fin 8) (Fin 8) ℤ) (D : Matrix (Fin 3) (Fin 3) ℤ) :
    (krZ B D).map (Int.cast : ℤ → ℝ) = kr (B.map Int.cast) (D.map Int.cast) := by
  ext i j
  simp [krZ, kr, Matrix.map_apply]
theorem X_cast : X = XZ.map (Int.cast : ℤ → ℝ) := by
  unfold X
  rw [XZ, kr_cast]
  rw [← Nx_cast]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.one_apply]
theorem Y_cast : Y = YZ.map (Int.cast : ℤ → ℝ) := by
  unfold Y
  rw [YZ, kr_cast]
  rw [← Nw_cast]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.one_apply]
theorem L_cast : L = LZ.map (Int.cast : ℤ → ℝ) := by
  unfold L
  rw [LZ, kr_cast]
  have hi : (1 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
    ext i j; simp [Matrix.map_apply, Matrix.one_apply]
  rw [hi]
  have ha : Matrix.map adTZ (Int.cast : ℤ → ℝ) = adT := by
    ext i j
    exact (adT_cast i j).symm
  rw [ha]
theorem adX_cast : adXf = adXZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [adXf, adXZ, Matrix.map_apply]
theorem adY_cast : adYf = adYZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [adYf, adYZ, Matrix.map_apply]
theorem K2_cast : Kmat2 = K2Z.map (Int.cast : ℤ → ℝ) := by
  unfold Kmat2 K2Z
  rw [← signed_cast]
  simp only [comp_cons, comp_nil, Int.cast_one, Int.cast_neg]
theorem Vxy_cast : CPhysZeroCurrentDerivativeClearing168.Vxy =
    VxyZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [CPhysZeroCurrentDerivativeClearing168.Vxy, VxyZ,
    Matrix.map_apply, Matrix.add_apply, krZ, kr, Int.cast_add, Int.cast_mul,
    K0_cast, K1_cast, adX_cast, adY_cast, Matrix.map_apply]
theorem VT_cast : CPhysZeroCurrentDerivativeClearing168.VT =
    VTZ.map (Int.cast : ℤ → ℝ) := by
  rw [VTZ, kr_cast, ← K2_cast]
  have ha : Matrix.map adTZ (Int.cast : ℤ → ℝ) = adT := by
    ext i j; exact (adT_cast i j).symm
  rw [ha]
  rfl
theorem O_cast : CPhysZeroFixedCorrection169Application.basis =
    OZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [CPhysZeroFixedCorrection169Application.basis, OZ, Matrix.map_apply,
    colsR_cast, Function.comp_def]

noncomputable def MZ : Fin 9 → Matrix (Fin 24) (Fin 24) ℤ :=
  ![YZ * G2Z, XZ * YZ * G2Z, YZ * LZ, XZ * YZ * LZ,
    VxyZ, VTZ, XZ * VxyZ, XZ * VTZ, 1]

noncomputable def col_6_0 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_6_0 : ∀ i : Fin 24, (MZ 0 * OZ) i 6 = col_6_0 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_6_1 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_6_1 : ∀ i : Fin 24, (MZ 1 * OZ) i 6 = col_6_1 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_6_2 : Fin 24 → ℤ := ![0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_6_2 : ∀ i : Fin 24, (MZ 2 * OZ) i 6 = col_6_2 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_6_3 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem action_6_3 : ∀ i : Fin 24, (MZ 3 * OZ) i 6 = col_6_3 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_6_4 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_6_4 : ∀ i : Fin 24, (MZ 4 * OZ) i 6 = col_6_4 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_6_5 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0]
theorem action_6_5 : ∀ i : Fin 24, (MZ 5 * OZ) i 6 = col_6_5 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_6_6 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_6_6 : ∀ i : Fin 24, (MZ 6 * OZ) i 6 = col_6_6 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_6_7 : Fin 24 → ℤ := ![0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_6_7 : ∀ i : Fin 24, (MZ 7 * OZ) i 6 = col_6_7 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_6_8 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem action_6_8 : ∀ i : Fin 24, (MZ 8 * OZ) i 6 = col_6_8 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_7_0 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,-2,0,0,0]
theorem action_7_0 : ∀ i : Fin 24, (MZ 0 * OZ) i 7 = col_7_0 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_7_1 : Fin 24 → ℤ := ![0,2,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_7_1 : ∀ i : Fin 24, (MZ 1 * OZ) i 7 = col_7_1 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_7_2 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0]
theorem action_7_2 : ∀ i : Fin 24, (MZ 2 * OZ) i 7 = col_7_2 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_7_3 : Fin 24 → ℤ := ![0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_7_3 : ∀ i : Fin 24, (MZ 3 * OZ) i 7 = col_7_3 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_7_4 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_7_4 : ∀ i : Fin 24, (MZ 4 * OZ) i 7 = col_7_4 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_7_5 : Fin 24 → ℤ := ![0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_7_5 : ∀ i : Fin 24, (MZ 5 * OZ) i 7 = col_7_5 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_7_6 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_7_6 : ∀ i : Fin 24, (MZ 6 * OZ) i 7 = col_7_6 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_7_7 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0]
theorem action_7_7 : ∀ i : Fin 24, (MZ 7 * OZ) i 7 = col_7_7 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_7_8 : Fin 24 → ℤ := ![0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_7_8 : ∀ i : Fin 24, (MZ 8 * OZ) i 7 = col_7_8 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_12_0 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_12_0 : ∀ i : Fin 24, (MZ 0 * OZ) i 12 = col_12_0 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_12_1 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_12_1 : ∀ i : Fin 24, (MZ 1 * OZ) i 12 = col_12_1 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_12_2 : Fin 24 → ℤ := ![0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_12_2 : ∀ i : Fin 24, (MZ 2 * OZ) i 12 = col_12_2 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_12_3 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0]
theorem action_12_3 : ∀ i : Fin 24, (MZ 3 * OZ) i 12 = col_12_3 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_12_4 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_12_4 : ∀ i : Fin 24, (MZ 4 * OZ) i 12 = col_12_4 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_12_5 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0]
theorem action_12_5 : ∀ i : Fin 24, (MZ 5 * OZ) i 12 = col_12_5 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_12_6 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_12_6 : ∀ i : Fin 24, (MZ 6 * OZ) i 12 = col_12_6 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_12_7 : Fin 24 → ℤ := ![0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_12_7 : ∀ i : Fin 24, (MZ 7 * OZ) i 12 = col_12_7 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_12_8 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0]
theorem action_12_8 : ∀ i : Fin 24, (MZ 8 * OZ) i 12 = col_12_8 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_13_0 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,-2,0,0,0,0]
theorem action_13_0 : ∀ i : Fin 24, (MZ 0 * OZ) i 13 = col_13_0 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_13_1 : Fin 24 → ℤ := ![0,0,-2,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_13_1 : ∀ i : Fin 24, (MZ 1 * OZ) i 13 = col_13_1 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [G2Z_eq_lit]
  decide +kernel

noncomputable def col_13_2 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0]
theorem action_13_2 : ∀ i : Fin 24, (MZ 2 * OZ) i 13 = col_13_2 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_13_3 : Fin 24 → ℤ := ![0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_13_3 : ∀ i : Fin 24, (MZ 3 * OZ) i 13 = col_13_3 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_13_4 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_13_4 : ∀ i : Fin 24, (MZ 4 * OZ) i 13 = col_13_4 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_13_5 : Fin 24 → ℤ := ![0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_13_5 : ∀ i : Fin 24, (MZ 5 * OZ) i 13 = col_13_5 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_13_6 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_13_6 : ∀ i : Fin 24, (MZ 6 * OZ) i 13 = col_13_6 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_13_7 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0]
theorem action_13_7 : ∀ i : Fin 24, (MZ 7 * OZ) i 13 = col_13_7 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

noncomputable def col_13_8 : Fin 24 → ℤ := ![0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem action_13_8 : ∀ i : Fin 24, (MZ 8 * OZ) i 13 = col_13_8 i := by
  simp only [MZ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  decide +kernel

end ZP2Shadow
