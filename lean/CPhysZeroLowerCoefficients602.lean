import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroLowerPotentialClearing173
import B557Sound
import DZBg0P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroLowerCoefficients602
noncomputable def idx (j : Fin 4) : Fin 24 := ⟨j.val, by omega⟩
noncomputable def O4 : Matrix (Fin 24) (Fin 4) ℝ :=
  fun i j => CPhysZeroFixedCorrection169Application.basis i (idx j)
noncomputable def C0 : Mat24 := (2 : ℝ) • (Y * G)
noncomputable def Z0 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, -2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0]]
noncomputable def cp0 : List ℤ := [0, 0, 12, 0, 40, 0, 12]
noncomputable def cpp0 : List ℤ := [0, 24, 0, 160, 0, 72]
noncomputable def C1 : Mat24 := (2 : ℝ) • (Y * L)
noncomputable def Z1 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -2],
  ![0, 0, 0, 0],
  ![0, 0, 0, 2],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0]]
noncomputable def cp1 : List ℤ := [0, 0, -24, 0, 48, 0, -24]
noncomputable def cpp1 : List ℤ := [0, -48, 0, 192, 0, -144]
noncomputable def C2 : Mat24 := (2 : ℝ) • (X * Y * G)
noncomputable def Z2 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -4],
  ![0, 0, 0, 0],
  ![0, -2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -4]]
noncomputable def cp2 : List ℤ := [0, -6, 0, -14, 0, 14, 0, 6]
noncomputable def cpp2 : List ℤ := [-6, 0, -42, 0, 70, 0, 42]
noncomputable def C3 : Mat24 := (2 : ℝ) • (X * Y * L)
noncomputable def Z3 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -2],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -2]]
noncomputable def cp3 : List ℤ := [0, 12, 0, -36, 0, 36, 0, -12]
noncomputable def cpp3 : List ℤ := [12, 0, -108, 0, 180, 0, -84]
noncomputable def C4 : Mat24 := (2 : ℝ) • (CPhysZeroCurrentDerivativeClearing168.Vxy)
noncomputable def Z4 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![2, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -4, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, -2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![2, 0, 0, 0]]
noncomputable def cp4 : List ℤ := [0, 6, 0, -18, 0, 18, 0, -6]
noncomputable def cpp4 : List ℤ := [6, 0, -54, 0, 90, 0, -42]
noncomputable def C5 : Mat24 := (2 : ℝ) • (CPhysZeroCurrentDerivativeClearing168.VT)
noncomputable def Z5 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -2],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -2]]
noncomputable def cp5 : List ℤ := [0, 6, 0, 78, 0, -78, 0, -6]
noncomputable def cpp5 : List ℤ := [6, 0, 234, 0, -390, 0, -42]
noncomputable def C6 : Mat24 := (2 : ℝ) • (X * CPhysZeroCurrentDerivativeClearing168.Vxy)
noncomputable def Z6 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 4, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![-2, 0, 0, 0],
  ![0, 0, 0, 0],
  ![2, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 2, 0, 0]]
noncomputable def cp6 : List ℤ := [-3, 0, 12, 0, -18, 0, 12, 0, -3]
noncomputable def cpp6 : List ℤ := [0, 24, 0, -72, 0, 72, 0, -24]
noncomputable def C7 : Mat24 := (2 : ℝ) • (X * CPhysZeroCurrentDerivativeClearing168.VT)
noncomputable def Z7 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 2],
  ![0, 0, 0, 0],
  ![0, 0, 0, -2],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -2, 0]]
noncomputable def cp7 : List ℤ := [-3, 0, -36, 0, 78, 0, -36, 0, -3]
noncomputable def cpp7 : List ℤ := [0, -72, 0, 312, 0, -216, 0, -24]
noncomputable def C8 : Mat24 := (2 : ℝ) • ((1 : Mat24))
noncomputable def Z8 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![2, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 2],
  ![0, 0, 0, 0],
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 2]]
noncomputable def cp8 : List ℤ := [0, -3, 0, -7, 0, 7, 0, 3]
noncomputable def cpp8 : List ℤ := [-3, 0, -21, 0, 35, 0, 21]
noncomputable def krZ (A : Matrix (Fin 8) (Fin 8) ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => A (slot i) (slot j) * B (fibre i) (fibre j)
noncomputable def XZ := krZ CPhysZeroCertificateBasis163.NxZ 1
noncomputable def YZ := krZ CPhysZeroCertificateBasis163.NwZ 1
noncomputable def LZ := krZ 1 CPhysZeroCertificateBasis163.adTZ
noncomputable def adXZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,0,1],![0,0,0],![-1,0,0]]
noncomputable def adYZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,-1,0],![1,0,0],![0,0,0]]
noncomputable def K2Z : Matrix (Fin 8) (Fin 8) ℤ := CPhysZeroCertificateBasis163.sgnZ ![1,0,7,6,5,4,3,2] ![1,-1,1,1,-1,1,-1,-1]
noncomputable def VxyZ := krZ CPhysZeroCertificateBasis163.K0Z adXZ + krZ CPhysZeroCertificateBasis163.K1Z adYZ
noncomputable def VTZ := krZ K2Z CPhysZeroCertificateBasis163.adTZ
noncomputable def O4Z : Matrix (Fin 24) (Fin 4) ℤ := fun i j => CPhysZeroCertificateBasis163.colsZ (idx j) i
theorem map_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply, Matrix.map_apply]
theorem map_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    (A + B).map (Int.cast : ℤ → ℝ) = A.map Int.cast + B.map Int.cast := by
  ext i j; simp [Matrix.map_apply]
theorem map_smul {m n : ℕ} (z : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    (z • A).map (Int.cast : ℤ → ℝ) = (z : ℝ) • A.map Int.cast := by
  ext i j; simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
theorem map_one (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.map_apply, Matrix.one_apply]
theorem kr_cast (A : Matrix (Fin 8) (Fin 8) ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ) :
    (krZ A B).map (Int.cast : ℤ → ℝ) = kr (A.map Int.cast) (B.map Int.cast) := by
  ext i j; simp [krZ, kr, Matrix.map_apply]
theorem adX_cast : adXZ.map (Int.cast : ℤ → ℝ) = adXf := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [adXZ, adXf, Matrix.map_apply]
theorem adY_cast : adYZ.map (Int.cast : ℤ → ℝ) = adYf := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [adYZ, adYf, Matrix.map_apply]
theorem adT_cast : Matrix.map CPhysZeroCertificateBasis163.adTZ (Int.cast : ℤ → ℝ) = adT := by
  ext i j; exact (CPhysZeroCertificateBasis163.adT_cast i j).symm
theorem K2_cast : K2Z.map (Int.cast : ℤ → ℝ) = Kmat2 := by
  unfold K2Z Kmat2
  rw [← CPhysZeroCertificateBasis163.signed_cast]
  simp only [CPhysZeroCertificateBasis163.comp_cons, CPhysZeroCertificateBasis163.comp_nil,
    Int.cast_one, Int.cast_neg]
theorem X_cast : X = XZ.map (Int.cast : ℤ → ℝ) := by
  simp only [X, XZ, kr_cast, map_one, ← CPhysZeroCertificateBasis163.Nx_cast]
theorem Y_cast : Y = YZ.map (Int.cast : ℤ → ℝ) := by
  simp only [Y, YZ, kr_cast, map_one, ← CPhysZeroCertificateBasis163.Nw_cast]
theorem L_cast : L = LZ.map (Int.cast : ℤ → ℝ) := by
  simp only [L, LZ, kr_cast, map_one, adT_cast]
theorem Vxy_cast : CPhysZeroCurrentDerivativeClearing168.Vxy = VxyZ.map (Int.cast : ℤ → ℝ) := by
  simp only [CPhysZeroCurrentDerivativeClearing168.Vxy, VxyZ, map_add, kr_cast, adX_cast, adY_cast,
    ← CPhysZeroCertificateBasis163.K0_cast, ← CPhysZeroCertificateBasis163.K1_cast]
theorem VT_cast : CPhysZeroCurrentDerivativeClearing168.VT = VTZ.map (Int.cast : ℤ → ℝ) := by
  simp only [CPhysZeroCurrentDerivativeClearing168.VT, VTZ, kr_cast, K2_cast, adT_cast]
theorem G_cast : G = (1/2 : ℝ) • CPhysZeroCertificateBasis163.G2lit.map (Int.cast : ℤ → ℝ) := by
  rw [CPhysZeroCertificateBasis163.G_cast, CPhysZeroCertificateBasis163.G2Z_eq_lit]
theorem O4_cast : O4 = O4Z.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [O4, O4Z, CPhysZeroFixedCorrection169Application.basis,
    CPhysZeroCertificateBasis163.colsR_cast, Function.comp_apply, Matrix.map_apply]
noncomputable def CZ0 : Matrix (Fin 24) (Fin 24) ℤ := YZ * CPhysZeroCertificateBasis163.G2lit
theorem C0_cast : C0 = CZ0.map (Int.cast : ℤ → ℝ) := by
  simp only [C0, CZ0, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ1 : Matrix (Fin 24) (Fin 24) ℤ := (2 : ℤ) • (YZ * LZ)
theorem C1_cast : C1 = CZ1.map (Int.cast : ℤ → ℝ) := by
  simp only [C1, CZ1, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ2 : Matrix (Fin 24) (Fin 24) ℤ := XZ * YZ * CPhysZeroCertificateBasis163.G2lit
theorem C2_cast : C2 = CZ2.map (Int.cast : ℤ → ℝ) := by
  simp only [C2, CZ2, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ3 : Matrix (Fin 24) (Fin 24) ℤ := (2 : ℤ) • (XZ * YZ * LZ)
theorem C3_cast : C3 = CZ3.map (Int.cast : ℤ → ℝ) := by
  simp only [C3, CZ3, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ4 : Matrix (Fin 24) (Fin 24) ℤ := (2 : ℤ) • VxyZ
theorem C4_cast : C4 = CZ4.map (Int.cast : ℤ → ℝ) := by
  simp only [C4, CZ4, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ5 : Matrix (Fin 24) (Fin 24) ℤ := (2 : ℤ) • VTZ
theorem C5_cast : C5 = CZ5.map (Int.cast : ℤ → ℝ) := by
  simp only [C5, CZ5, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ6 : Matrix (Fin 24) (Fin 24) ℤ := (2 : ℤ) • (XZ * VxyZ)
theorem C6_cast : C6 = CZ6.map (Int.cast : ℤ → ℝ) := by
  simp only [C6, CZ6, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ7 : Matrix (Fin 24) (Fin 24) ℤ := (2 : ℤ) • (XZ * VTZ)
theorem C7_cast : C7 = CZ7.map (Int.cast : ℤ → ℝ) := by
  simp only [C7, CZ7, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def CZ8 : Matrix (Fin 24) (Fin 24) ℤ := (2 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ)
theorem C8_cast : C8 = CZ8.map (Int.cast : ℤ → ℝ) := by
  simp only [C8, CZ8, map_mul, map_smul, map_one, X_cast, Y_cast, G_cast, L_cast, Vxy_cast, VT_cast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
noncomputable def B0 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -4],
  ![0, 0, 0, 0]]
theorem B0_row0 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 0 j) = B0 0 := by decide +kernel
theorem B0_row1 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 1 j) = B0 1 := by decide +kernel
theorem B0_row2 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 2 j) = B0 2 := by decide +kernel
theorem B0_row3 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 3 j) = B0 3 := by decide +kernel
theorem B0_row4 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 4 j) = B0 4 := by decide +kernel
theorem B0_row5 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 5 j) = B0 5 := by decide +kernel
theorem B0_row6 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 6 j) = B0 6 := by decide +kernel
theorem B0_row7 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 7 j) = B0 7 := by decide +kernel
theorem B0_row8 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 8 j) = B0 8 := by decide +kernel
theorem B0_row9 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 9 j) = B0 9 := by decide +kernel
theorem B0_row10 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 10 j) = B0 10 := by decide +kernel
theorem B0_row11 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 11 j) = B0 11 := by decide +kernel
theorem B0_row12 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 12 j) = B0 12 := by decide +kernel
theorem B0_row13 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 13 j) = B0 13 := by decide +kernel
theorem B0_row14 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 14 j) = B0 14 := by decide +kernel
theorem B0_row15 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 15 j) = B0 15 := by decide +kernel
theorem B0_row16 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 16 j) = B0 16 := by decide +kernel
theorem B0_row17 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 17 j) = B0 17 := by decide +kernel
theorem B0_row18 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 18 j) = B0 18 := by decide +kernel
theorem B0_row19 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 19 j) = B0 19 := by decide +kernel
theorem B0_row20 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 20 j) = B0 20 := by decide +kernel
theorem B0_row21 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 21 j) = B0 21 := by decide +kernel
theorem B0_row22 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 22 j) = B0 22 := by decide +kernel
theorem B0_row23 : (fun j => (CPhysZeroCertificateBasis163.G2lit * O4Z) 23 j) = B0 23 := by decide +kernel
theorem B0_integer : CPhysZeroCertificateBasis163.G2lit * O4Z = B0 := by
  funext i
  fin_cases i
  · exact B0_row0
  · exact B0_row1
  · exact B0_row2
  · exact B0_row3
  · exact B0_row4
  · exact B0_row5
  · exact B0_row6
  · exact B0_row7
  · exact B0_row8
  · exact B0_row9
  · exact B0_row10
  · exact B0_row11
  · exact B0_row12
  · exact B0_row13
  · exact B0_row14
  · exact B0_row15
  · exact B0_row16
  · exact B0_row17
  · exact B0_row18
  · exact B0_row19
  · exact B0_row20
  · exact B0_row21
  · exact B0_row22
  · exact B0_row23
noncomputable def B1 : Matrix (Fin 24) (Fin 4) ℤ :=
  ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -1],
  ![0, 0, 0, 0]]
theorem B1_row0 : (fun j => (LZ * O4Z) 0 j) = B1 0 := by decide +kernel
theorem B1_row1 : (fun j => (LZ * O4Z) 1 j) = B1 1 := by decide +kernel
theorem B1_row2 : (fun j => (LZ * O4Z) 2 j) = B1 2 := by decide +kernel
theorem B1_row3 : (fun j => (LZ * O4Z) 3 j) = B1 3 := by decide +kernel
theorem B1_row4 : (fun j => (LZ * O4Z) 4 j) = B1 4 := by decide +kernel
theorem B1_row5 : (fun j => (LZ * O4Z) 5 j) = B1 5 := by decide +kernel
theorem B1_row6 : (fun j => (LZ * O4Z) 6 j) = B1 6 := by decide +kernel
theorem B1_row7 : (fun j => (LZ * O4Z) 7 j) = B1 7 := by decide +kernel
theorem B1_row8 : (fun j => (LZ * O4Z) 8 j) = B1 8 := by decide +kernel
theorem B1_row9 : (fun j => (LZ * O4Z) 9 j) = B1 9 := by decide +kernel
theorem B1_row10 : (fun j => (LZ * O4Z) 10 j) = B1 10 := by decide +kernel
theorem B1_row11 : (fun j => (LZ * O4Z) 11 j) = B1 11 := by decide +kernel
theorem B1_row12 : (fun j => (LZ * O4Z) 12 j) = B1 12 := by decide +kernel
theorem B1_row13 : (fun j => (LZ * O4Z) 13 j) = B1 13 := by decide +kernel
theorem B1_row14 : (fun j => (LZ * O4Z) 14 j) = B1 14 := by decide +kernel
theorem B1_row15 : (fun j => (LZ * O4Z) 15 j) = B1 15 := by decide +kernel
theorem B1_row16 : (fun j => (LZ * O4Z) 16 j) = B1 16 := by decide +kernel
theorem B1_row17 : (fun j => (LZ * O4Z) 17 j) = B1 17 := by decide +kernel
theorem B1_row18 : (fun j => (LZ * O4Z) 18 j) = B1 18 := by decide +kernel
theorem B1_row19 : (fun j => (LZ * O4Z) 19 j) = B1 19 := by decide +kernel
theorem B1_row20 : (fun j => (LZ * O4Z) 20 j) = B1 20 := by decide +kernel
theorem B1_row21 : (fun j => (LZ * O4Z) 21 j) = B1 21 := by decide +kernel
theorem B1_row22 : (fun j => (LZ * O4Z) 22 j) = B1 22 := by decide +kernel
theorem B1_row23 : (fun j => (LZ * O4Z) 23 j) = B1 23 := by decide +kernel
theorem B1_integer : LZ * O4Z = B1 := by
  funext i
  fin_cases i
  · exact B1_row0
  · exact B1_row1
  · exact B1_row2
  · exact B1_row3
  · exact B1_row4
  · exact B1_row5
  · exact B1_row6
  · exact B1_row7
  · exact B1_row8
  · exact B1_row9
  · exact B1_row10
  · exact B1_row11
  · exact B1_row12
  · exact B1_row13
  · exact B1_row14
  · exact B1_row15
  · exact B1_row16
  · exact B1_row17
  · exact B1_row18
  · exact B1_row19
  · exact B1_row20
  · exact B1_row21
  · exact B1_row22
  · exact B1_row23
theorem C0_row0 : (fun j => (YZ * B0) 0 j) = Z0 0 := by decide +kernel
theorem C0_row1 : (fun j => (YZ * B0) 1 j) = Z0 1 := by decide +kernel
theorem C0_row2 : (fun j => (YZ * B0) 2 j) = Z0 2 := by decide +kernel
theorem C0_row3 : (fun j => (YZ * B0) 3 j) = Z0 3 := by decide +kernel
theorem C0_row4 : (fun j => (YZ * B0) 4 j) = Z0 4 := by decide +kernel
theorem C0_row5 : (fun j => (YZ * B0) 5 j) = Z0 5 := by decide +kernel
theorem C0_row6 : (fun j => (YZ * B0) 6 j) = Z0 6 := by decide +kernel
theorem C0_row7 : (fun j => (YZ * B0) 7 j) = Z0 7 := by decide +kernel
theorem C0_row8 : (fun j => (YZ * B0) 8 j) = Z0 8 := by decide +kernel
theorem C0_row9 : (fun j => (YZ * B0) 9 j) = Z0 9 := by decide +kernel
theorem C0_row10 : (fun j => (YZ * B0) 10 j) = Z0 10 := by decide +kernel
theorem C0_row11 : (fun j => (YZ * B0) 11 j) = Z0 11 := by decide +kernel
theorem C0_row12 : (fun j => (YZ * B0) 12 j) = Z0 12 := by decide +kernel
theorem C0_row13 : (fun j => (YZ * B0) 13 j) = Z0 13 := by decide +kernel
theorem C0_row14 : (fun j => (YZ * B0) 14 j) = Z0 14 := by decide +kernel
theorem C0_row15 : (fun j => (YZ * B0) 15 j) = Z0 15 := by decide +kernel
theorem C0_row16 : (fun j => (YZ * B0) 16 j) = Z0 16 := by decide +kernel
theorem C0_row17 : (fun j => (YZ * B0) 17 j) = Z0 17 := by decide +kernel
theorem C0_row18 : (fun j => (YZ * B0) 18 j) = Z0 18 := by decide +kernel
theorem C0_row19 : (fun j => (YZ * B0) 19 j) = Z0 19 := by decide +kernel
theorem C0_row20 : (fun j => (YZ * B0) 20 j) = Z0 20 := by decide +kernel
theorem C0_row21 : (fun j => (YZ * B0) 21 j) = Z0 21 := by decide +kernel
theorem C0_row22 : (fun j => (YZ * B0) 22 j) = Z0 22 := by decide +kernel
theorem C0_row23 : (fun j => (YZ * B0) 23 j) = Z0 23 := by decide +kernel
theorem C0_reduced : YZ * B0 = Z0 := by
  funext i
  fin_cases i
  · exact C0_row0
  · exact C0_row1
  · exact C0_row2
  · exact C0_row3
  · exact C0_row4
  · exact C0_row5
  · exact C0_row6
  · exact C0_row7
  · exact C0_row8
  · exact C0_row9
  · exact C0_row10
  · exact C0_row11
  · exact C0_row12
  · exact C0_row13
  · exact C0_row14
  · exact C0_row15
  · exact C0_row16
  · exact C0_row17
  · exact C0_row18
  · exact C0_row19
  · exact C0_row20
  · exact C0_row21
  · exact C0_row22
  · exact C0_row23
theorem C0_integer : CZ0 * O4Z = Z0 := by
  rw [CZ0, Matrix.mul_assoc, B0_integer, C0_reduced]
theorem C0_columns : C0 * O4 = Z0.map (Int.cast : ℤ → ℝ) := by
  rw [C0_cast, O4_cast, ← map_mul, C0_integer]
theorem C1_row0 : (fun j => ((2 : ℤ) • (YZ * B1)) 0 j) = Z1 0 := by decide +kernel
theorem C1_row1 : (fun j => ((2 : ℤ) • (YZ * B1)) 1 j) = Z1 1 := by decide +kernel
theorem C1_row2 : (fun j => ((2 : ℤ) • (YZ * B1)) 2 j) = Z1 2 := by decide +kernel
theorem C1_row3 : (fun j => ((2 : ℤ) • (YZ * B1)) 3 j) = Z1 3 := by decide +kernel
theorem C1_row4 : (fun j => ((2 : ℤ) • (YZ * B1)) 4 j) = Z1 4 := by decide +kernel
theorem C1_row5 : (fun j => ((2 : ℤ) • (YZ * B1)) 5 j) = Z1 5 := by decide +kernel
theorem C1_row6 : (fun j => ((2 : ℤ) • (YZ * B1)) 6 j) = Z1 6 := by decide +kernel
theorem C1_row7 : (fun j => ((2 : ℤ) • (YZ * B1)) 7 j) = Z1 7 := by decide +kernel
theorem C1_row8 : (fun j => ((2 : ℤ) • (YZ * B1)) 8 j) = Z1 8 := by decide +kernel
theorem C1_row9 : (fun j => ((2 : ℤ) • (YZ * B1)) 9 j) = Z1 9 := by decide +kernel
theorem C1_row10 : (fun j => ((2 : ℤ) • (YZ * B1)) 10 j) = Z1 10 := by decide +kernel
theorem C1_row11 : (fun j => ((2 : ℤ) • (YZ * B1)) 11 j) = Z1 11 := by decide +kernel
theorem C1_row12 : (fun j => ((2 : ℤ) • (YZ * B1)) 12 j) = Z1 12 := by decide +kernel
theorem C1_row13 : (fun j => ((2 : ℤ) • (YZ * B1)) 13 j) = Z1 13 := by decide +kernel
theorem C1_row14 : (fun j => ((2 : ℤ) • (YZ * B1)) 14 j) = Z1 14 := by decide +kernel
theorem C1_row15 : (fun j => ((2 : ℤ) • (YZ * B1)) 15 j) = Z1 15 := by decide +kernel
theorem C1_row16 : (fun j => ((2 : ℤ) • (YZ * B1)) 16 j) = Z1 16 := by decide +kernel
theorem C1_row17 : (fun j => ((2 : ℤ) • (YZ * B1)) 17 j) = Z1 17 := by decide +kernel
theorem C1_row18 : (fun j => ((2 : ℤ) • (YZ * B1)) 18 j) = Z1 18 := by decide +kernel
theorem C1_row19 : (fun j => ((2 : ℤ) • (YZ * B1)) 19 j) = Z1 19 := by decide +kernel
theorem C1_row20 : (fun j => ((2 : ℤ) • (YZ * B1)) 20 j) = Z1 20 := by decide +kernel
theorem C1_row21 : (fun j => ((2 : ℤ) • (YZ * B1)) 21 j) = Z1 21 := by decide +kernel
theorem C1_row22 : (fun j => ((2 : ℤ) • (YZ * B1)) 22 j) = Z1 22 := by decide +kernel
theorem C1_row23 : (fun j => ((2 : ℤ) • (YZ * B1)) 23 j) = Z1 23 := by decide +kernel
theorem C1_reduced : (2 : ℤ) • (YZ * B1) = Z1 := by
  funext i
  fin_cases i
  · exact C1_row0
  · exact C1_row1
  · exact C1_row2
  · exact C1_row3
  · exact C1_row4
  · exact C1_row5
  · exact C1_row6
  · exact C1_row7
  · exact C1_row8
  · exact C1_row9
  · exact C1_row10
  · exact C1_row11
  · exact C1_row12
  · exact C1_row13
  · exact C1_row14
  · exact C1_row15
  · exact C1_row16
  · exact C1_row17
  · exact C1_row18
  · exact C1_row19
  · exact C1_row20
  · exact C1_row21
  · exact C1_row22
  · exact C1_row23
theorem C1_integer : CZ1 * O4Z = Z1 := by
  rw [CZ1, Matrix.smul_mul, Matrix.mul_assoc, B1_integer, C1_reduced]
theorem C1_columns : C1 * O4 = Z1.map (Int.cast : ℤ → ℝ) := by
  rw [C1_cast, O4_cast, ← map_mul, C1_integer]
theorem C2_row0 : (fun j => (XZ * Z0) 0 j) = Z2 0 := by decide +kernel
theorem C2_row1 : (fun j => (XZ * Z0) 1 j) = Z2 1 := by decide +kernel
theorem C2_row2 : (fun j => (XZ * Z0) 2 j) = Z2 2 := by decide +kernel
theorem C2_row3 : (fun j => (XZ * Z0) 3 j) = Z2 3 := by decide +kernel
theorem C2_row4 : (fun j => (XZ * Z0) 4 j) = Z2 4 := by decide +kernel
theorem C2_row5 : (fun j => (XZ * Z0) 5 j) = Z2 5 := by decide +kernel
theorem C2_row6 : (fun j => (XZ * Z0) 6 j) = Z2 6 := by decide +kernel
theorem C2_row7 : (fun j => (XZ * Z0) 7 j) = Z2 7 := by decide +kernel
theorem C2_row8 : (fun j => (XZ * Z0) 8 j) = Z2 8 := by decide +kernel
theorem C2_row9 : (fun j => (XZ * Z0) 9 j) = Z2 9 := by decide +kernel
theorem C2_row10 : (fun j => (XZ * Z0) 10 j) = Z2 10 := by decide +kernel
theorem C2_row11 : (fun j => (XZ * Z0) 11 j) = Z2 11 := by decide +kernel
theorem C2_row12 : (fun j => (XZ * Z0) 12 j) = Z2 12 := by decide +kernel
theorem C2_row13 : (fun j => (XZ * Z0) 13 j) = Z2 13 := by decide +kernel
theorem C2_row14 : (fun j => (XZ * Z0) 14 j) = Z2 14 := by decide +kernel
theorem C2_row15 : (fun j => (XZ * Z0) 15 j) = Z2 15 := by decide +kernel
theorem C2_row16 : (fun j => (XZ * Z0) 16 j) = Z2 16 := by decide +kernel
theorem C2_row17 : (fun j => (XZ * Z0) 17 j) = Z2 17 := by decide +kernel
theorem C2_row18 : (fun j => (XZ * Z0) 18 j) = Z2 18 := by decide +kernel
theorem C2_row19 : (fun j => (XZ * Z0) 19 j) = Z2 19 := by decide +kernel
theorem C2_row20 : (fun j => (XZ * Z0) 20 j) = Z2 20 := by decide +kernel
theorem C2_row21 : (fun j => (XZ * Z0) 21 j) = Z2 21 := by decide +kernel
theorem C2_row22 : (fun j => (XZ * Z0) 22 j) = Z2 22 := by decide +kernel
theorem C2_row23 : (fun j => (XZ * Z0) 23 j) = Z2 23 := by decide +kernel
theorem C2_reduced : XZ * Z0 = Z2 := by
  funext i
  fin_cases i
  · exact C2_row0
  · exact C2_row1
  · exact C2_row2
  · exact C2_row3
  · exact C2_row4
  · exact C2_row5
  · exact C2_row6
  · exact C2_row7
  · exact C2_row8
  · exact C2_row9
  · exact C2_row10
  · exact C2_row11
  · exact C2_row12
  · exact C2_row13
  · exact C2_row14
  · exact C2_row15
  · exact C2_row16
  · exact C2_row17
  · exact C2_row18
  · exact C2_row19
  · exact C2_row20
  · exact C2_row21
  · exact C2_row22
  · exact C2_row23
theorem C2_integer : CZ2 * O4Z = Z2 := by
  calc
    CZ2 * O4Z = XZ * (CZ0 * O4Z) := by simp only [CZ2, CZ0, Matrix.mul_assoc]
    _ = XZ * Z0 := by rw [C0_integer]
    _ = Z2 := C2_reduced
theorem C2_columns : C2 * O4 = Z2.map (Int.cast : ℤ → ℝ) := by
  rw [C2_cast, O4_cast, ← map_mul, C2_integer]
theorem C3_row0 : (fun j => (XZ * Z1) 0 j) = Z3 0 := by decide +kernel
theorem C3_row1 : (fun j => (XZ * Z1) 1 j) = Z3 1 := by decide +kernel
theorem C3_row2 : (fun j => (XZ * Z1) 2 j) = Z3 2 := by decide +kernel
theorem C3_row3 : (fun j => (XZ * Z1) 3 j) = Z3 3 := by decide +kernel
theorem C3_row4 : (fun j => (XZ * Z1) 4 j) = Z3 4 := by decide +kernel
theorem C3_row5 : (fun j => (XZ * Z1) 5 j) = Z3 5 := by decide +kernel
theorem C3_row6 : (fun j => (XZ * Z1) 6 j) = Z3 6 := by decide +kernel
theorem C3_row7 : (fun j => (XZ * Z1) 7 j) = Z3 7 := by decide +kernel
theorem C3_row8 : (fun j => (XZ * Z1) 8 j) = Z3 8 := by decide +kernel
theorem C3_row9 : (fun j => (XZ * Z1) 9 j) = Z3 9 := by decide +kernel
theorem C3_row10 : (fun j => (XZ * Z1) 10 j) = Z3 10 := by decide +kernel
theorem C3_row11 : (fun j => (XZ * Z1) 11 j) = Z3 11 := by decide +kernel
theorem C3_row12 : (fun j => (XZ * Z1) 12 j) = Z3 12 := by decide +kernel
theorem C3_row13 : (fun j => (XZ * Z1) 13 j) = Z3 13 := by decide +kernel
theorem C3_row14 : (fun j => (XZ * Z1) 14 j) = Z3 14 := by decide +kernel
theorem C3_row15 : (fun j => (XZ * Z1) 15 j) = Z3 15 := by decide +kernel
theorem C3_row16 : (fun j => (XZ * Z1) 16 j) = Z3 16 := by decide +kernel
theorem C3_row17 : (fun j => (XZ * Z1) 17 j) = Z3 17 := by decide +kernel
theorem C3_row18 : (fun j => (XZ * Z1) 18 j) = Z3 18 := by decide +kernel
theorem C3_row19 : (fun j => (XZ * Z1) 19 j) = Z3 19 := by decide +kernel
theorem C3_row20 : (fun j => (XZ * Z1) 20 j) = Z3 20 := by decide +kernel
theorem C3_row21 : (fun j => (XZ * Z1) 21 j) = Z3 21 := by decide +kernel
theorem C3_row22 : (fun j => (XZ * Z1) 22 j) = Z3 22 := by decide +kernel
theorem C3_row23 : (fun j => (XZ * Z1) 23 j) = Z3 23 := by decide +kernel
theorem C3_reduced : XZ * Z1 = Z3 := by
  funext i
  fin_cases i
  · exact C3_row0
  · exact C3_row1
  · exact C3_row2
  · exact C3_row3
  · exact C3_row4
  · exact C3_row5
  · exact C3_row6
  · exact C3_row7
  · exact C3_row8
  · exact C3_row9
  · exact C3_row10
  · exact C3_row11
  · exact C3_row12
  · exact C3_row13
  · exact C3_row14
  · exact C3_row15
  · exact C3_row16
  · exact C3_row17
  · exact C3_row18
  · exact C3_row19
  · exact C3_row20
  · exact C3_row21
  · exact C3_row22
  · exact C3_row23
theorem C3_integer : CZ3 * O4Z = Z3 := by
  calc
    CZ3 * O4Z = XZ * (CZ1 * O4Z) := by
      simp only [CZ3, CZ1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = XZ * Z1 := by rw [C1_integer]
    _ = Z3 := C3_reduced
theorem C3_columns : C3 * O4 = Z3.map (Int.cast : ℤ → ℝ) := by
  rw [C3_cast, O4_cast, ← map_mul, C3_integer]
theorem C4_row0 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 0 j) = Z4 0 := by decide +kernel
theorem C4_row1 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 1 j) = Z4 1 := by decide +kernel
theorem C4_row2 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 2 j) = Z4 2 := by decide +kernel
theorem C4_row3 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 3 j) = Z4 3 := by decide +kernel
theorem C4_row4 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 4 j) = Z4 4 := by decide +kernel
theorem C4_row5 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 5 j) = Z4 5 := by decide +kernel
theorem C4_row6 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 6 j) = Z4 6 := by decide +kernel
theorem C4_row7 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 7 j) = Z4 7 := by decide +kernel
theorem C4_row8 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 8 j) = Z4 8 := by decide +kernel
theorem C4_row9 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 9 j) = Z4 9 := by decide +kernel
theorem C4_row10 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 10 j) = Z4 10 := by decide +kernel
theorem C4_row11 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 11 j) = Z4 11 := by decide +kernel
theorem C4_row12 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 12 j) = Z4 12 := by decide +kernel
theorem C4_row13 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 13 j) = Z4 13 := by decide +kernel
theorem C4_row14 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 14 j) = Z4 14 := by decide +kernel
theorem C4_row15 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 15 j) = Z4 15 := by decide +kernel
theorem C4_row16 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 16 j) = Z4 16 := by decide +kernel
theorem C4_row17 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 17 j) = Z4 17 := by decide +kernel
theorem C4_row18 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 18 j) = Z4 18 := by decide +kernel
theorem C4_row19 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 19 j) = Z4 19 := by decide +kernel
theorem C4_row20 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 20 j) = Z4 20 := by decide +kernel
theorem C4_row21 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 21 j) = Z4 21 := by decide +kernel
theorem C4_row22 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 22 j) = Z4 22 := by decide +kernel
theorem C4_row23 : (fun j => ((2 : ℤ) • (VxyZ * O4Z)) 23 j) = Z4 23 := by decide +kernel
theorem C4_reduced : (2 : ℤ) • (VxyZ * O4Z) = Z4 := by
  funext i
  fin_cases i
  · exact C4_row0
  · exact C4_row1
  · exact C4_row2
  · exact C4_row3
  · exact C4_row4
  · exact C4_row5
  · exact C4_row6
  · exact C4_row7
  · exact C4_row8
  · exact C4_row9
  · exact C4_row10
  · exact C4_row11
  · exact C4_row12
  · exact C4_row13
  · exact C4_row14
  · exact C4_row15
  · exact C4_row16
  · exact C4_row17
  · exact C4_row18
  · exact C4_row19
  · exact C4_row20
  · exact C4_row21
  · exact C4_row22
  · exact C4_row23
theorem C4_integer : CZ4 * O4Z = Z4 := by
  simpa only [CZ4, Matrix.smul_mul, Matrix.one_mul] using C4_reduced
theorem C4_columns : C4 * O4 = Z4.map (Int.cast : ℤ → ℝ) := by
  rw [C4_cast, O4_cast, ← map_mul, C4_integer]
theorem C5_row0 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 0 j) = Z5 0 := by decide +kernel
theorem C5_row1 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 1 j) = Z5 1 := by decide +kernel
theorem C5_row2 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 2 j) = Z5 2 := by decide +kernel
theorem C5_row3 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 3 j) = Z5 3 := by decide +kernel
theorem C5_row4 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 4 j) = Z5 4 := by decide +kernel
theorem C5_row5 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 5 j) = Z5 5 := by decide +kernel
theorem C5_row6 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 6 j) = Z5 6 := by decide +kernel
theorem C5_row7 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 7 j) = Z5 7 := by decide +kernel
theorem C5_row8 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 8 j) = Z5 8 := by decide +kernel
theorem C5_row9 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 9 j) = Z5 9 := by decide +kernel
theorem C5_row10 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 10 j) = Z5 10 := by decide +kernel
theorem C5_row11 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 11 j) = Z5 11 := by decide +kernel
theorem C5_row12 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 12 j) = Z5 12 := by decide +kernel
theorem C5_row13 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 13 j) = Z5 13 := by decide +kernel
theorem C5_row14 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 14 j) = Z5 14 := by decide +kernel
theorem C5_row15 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 15 j) = Z5 15 := by decide +kernel
theorem C5_row16 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 16 j) = Z5 16 := by decide +kernel
theorem C5_row17 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 17 j) = Z5 17 := by decide +kernel
theorem C5_row18 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 18 j) = Z5 18 := by decide +kernel
theorem C5_row19 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 19 j) = Z5 19 := by decide +kernel
theorem C5_row20 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 20 j) = Z5 20 := by decide +kernel
theorem C5_row21 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 21 j) = Z5 21 := by decide +kernel
theorem C5_row22 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 22 j) = Z5 22 := by decide +kernel
theorem C5_row23 : (fun j => ((2 : ℤ) • (VTZ * O4Z)) 23 j) = Z5 23 := by decide +kernel
theorem C5_reduced : (2 : ℤ) • (VTZ * O4Z) = Z5 := by
  funext i
  fin_cases i
  · exact C5_row0
  · exact C5_row1
  · exact C5_row2
  · exact C5_row3
  · exact C5_row4
  · exact C5_row5
  · exact C5_row6
  · exact C5_row7
  · exact C5_row8
  · exact C5_row9
  · exact C5_row10
  · exact C5_row11
  · exact C5_row12
  · exact C5_row13
  · exact C5_row14
  · exact C5_row15
  · exact C5_row16
  · exact C5_row17
  · exact C5_row18
  · exact C5_row19
  · exact C5_row20
  · exact C5_row21
  · exact C5_row22
  · exact C5_row23
theorem C5_integer : CZ5 * O4Z = Z5 := by
  simpa only [CZ5, Matrix.smul_mul, Matrix.one_mul] using C5_reduced
theorem C5_columns : C5 * O4 = Z5.map (Int.cast : ℤ → ℝ) := by
  rw [C5_cast, O4_cast, ← map_mul, C5_integer]
theorem C6_row0 : (fun j => (XZ * Z4) 0 j) = Z6 0 := by decide +kernel
theorem C6_row1 : (fun j => (XZ * Z4) 1 j) = Z6 1 := by decide +kernel
theorem C6_row2 : (fun j => (XZ * Z4) 2 j) = Z6 2 := by decide +kernel
theorem C6_row3 : (fun j => (XZ * Z4) 3 j) = Z6 3 := by decide +kernel
theorem C6_row4 : (fun j => (XZ * Z4) 4 j) = Z6 4 := by decide +kernel
theorem C6_row5 : (fun j => (XZ * Z4) 5 j) = Z6 5 := by decide +kernel
theorem C6_row6 : (fun j => (XZ * Z4) 6 j) = Z6 6 := by decide +kernel
theorem C6_row7 : (fun j => (XZ * Z4) 7 j) = Z6 7 := by decide +kernel
theorem C6_row8 : (fun j => (XZ * Z4) 8 j) = Z6 8 := by decide +kernel
theorem C6_row9 : (fun j => (XZ * Z4) 9 j) = Z6 9 := by decide +kernel
theorem C6_row10 : (fun j => (XZ * Z4) 10 j) = Z6 10 := by decide +kernel
theorem C6_row11 : (fun j => (XZ * Z4) 11 j) = Z6 11 := by decide +kernel
theorem C6_row12 : (fun j => (XZ * Z4) 12 j) = Z6 12 := by decide +kernel
theorem C6_row13 : (fun j => (XZ * Z4) 13 j) = Z6 13 := by decide +kernel
theorem C6_row14 : (fun j => (XZ * Z4) 14 j) = Z6 14 := by decide +kernel
theorem C6_row15 : (fun j => (XZ * Z4) 15 j) = Z6 15 := by decide +kernel
theorem C6_row16 : (fun j => (XZ * Z4) 16 j) = Z6 16 := by decide +kernel
theorem C6_row17 : (fun j => (XZ * Z4) 17 j) = Z6 17 := by decide +kernel
theorem C6_row18 : (fun j => (XZ * Z4) 18 j) = Z6 18 := by decide +kernel
theorem C6_row19 : (fun j => (XZ * Z4) 19 j) = Z6 19 := by decide +kernel
theorem C6_row20 : (fun j => (XZ * Z4) 20 j) = Z6 20 := by decide +kernel
theorem C6_row21 : (fun j => (XZ * Z4) 21 j) = Z6 21 := by decide +kernel
theorem C6_row22 : (fun j => (XZ * Z4) 22 j) = Z6 22 := by decide +kernel
theorem C6_row23 : (fun j => (XZ * Z4) 23 j) = Z6 23 := by decide +kernel
theorem C6_reduced : XZ * Z4 = Z6 := by
  funext i
  fin_cases i
  · exact C6_row0
  · exact C6_row1
  · exact C6_row2
  · exact C6_row3
  · exact C6_row4
  · exact C6_row5
  · exact C6_row6
  · exact C6_row7
  · exact C6_row8
  · exact C6_row9
  · exact C6_row10
  · exact C6_row11
  · exact C6_row12
  · exact C6_row13
  · exact C6_row14
  · exact C6_row15
  · exact C6_row16
  · exact C6_row17
  · exact C6_row18
  · exact C6_row19
  · exact C6_row20
  · exact C6_row21
  · exact C6_row22
  · exact C6_row23
theorem C6_integer : CZ6 * O4Z = Z6 := by
  calc
    CZ6 * O4Z = XZ * (CZ4 * O4Z) := by
      simp only [CZ6, CZ4, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = XZ * Z4 := by rw [C4_integer]
    _ = Z6 := C6_reduced
theorem C6_columns : C6 * O4 = Z6.map (Int.cast : ℤ → ℝ) := by
  rw [C6_cast, O4_cast, ← map_mul, C6_integer]
theorem C7_row0 : (fun j => (XZ * Z5) 0 j) = Z7 0 := by decide +kernel
theorem C7_row1 : (fun j => (XZ * Z5) 1 j) = Z7 1 := by decide +kernel
theorem C7_row2 : (fun j => (XZ * Z5) 2 j) = Z7 2 := by decide +kernel
theorem C7_row3 : (fun j => (XZ * Z5) 3 j) = Z7 3 := by decide +kernel
theorem C7_row4 : (fun j => (XZ * Z5) 4 j) = Z7 4 := by decide +kernel
theorem C7_row5 : (fun j => (XZ * Z5) 5 j) = Z7 5 := by decide +kernel
theorem C7_row6 : (fun j => (XZ * Z5) 6 j) = Z7 6 := by decide +kernel
theorem C7_row7 : (fun j => (XZ * Z5) 7 j) = Z7 7 := by decide +kernel
theorem C7_row8 : (fun j => (XZ * Z5) 8 j) = Z7 8 := by decide +kernel
theorem C7_row9 : (fun j => (XZ * Z5) 9 j) = Z7 9 := by decide +kernel
theorem C7_row10 : (fun j => (XZ * Z5) 10 j) = Z7 10 := by decide +kernel
theorem C7_row11 : (fun j => (XZ * Z5) 11 j) = Z7 11 := by decide +kernel
theorem C7_row12 : (fun j => (XZ * Z5) 12 j) = Z7 12 := by decide +kernel
theorem C7_row13 : (fun j => (XZ * Z5) 13 j) = Z7 13 := by decide +kernel
theorem C7_row14 : (fun j => (XZ * Z5) 14 j) = Z7 14 := by decide +kernel
theorem C7_row15 : (fun j => (XZ * Z5) 15 j) = Z7 15 := by decide +kernel
theorem C7_row16 : (fun j => (XZ * Z5) 16 j) = Z7 16 := by decide +kernel
theorem C7_row17 : (fun j => (XZ * Z5) 17 j) = Z7 17 := by decide +kernel
theorem C7_row18 : (fun j => (XZ * Z5) 18 j) = Z7 18 := by decide +kernel
theorem C7_row19 : (fun j => (XZ * Z5) 19 j) = Z7 19 := by decide +kernel
theorem C7_row20 : (fun j => (XZ * Z5) 20 j) = Z7 20 := by decide +kernel
theorem C7_row21 : (fun j => (XZ * Z5) 21 j) = Z7 21 := by decide +kernel
theorem C7_row22 : (fun j => (XZ * Z5) 22 j) = Z7 22 := by decide +kernel
theorem C7_row23 : (fun j => (XZ * Z5) 23 j) = Z7 23 := by decide +kernel
theorem C7_reduced : XZ * Z5 = Z7 := by
  funext i
  fin_cases i
  · exact C7_row0
  · exact C7_row1
  · exact C7_row2
  · exact C7_row3
  · exact C7_row4
  · exact C7_row5
  · exact C7_row6
  · exact C7_row7
  · exact C7_row8
  · exact C7_row9
  · exact C7_row10
  · exact C7_row11
  · exact C7_row12
  · exact C7_row13
  · exact C7_row14
  · exact C7_row15
  · exact C7_row16
  · exact C7_row17
  · exact C7_row18
  · exact C7_row19
  · exact C7_row20
  · exact C7_row21
  · exact C7_row22
  · exact C7_row23
theorem C7_integer : CZ7 * O4Z = Z7 := by
  calc
    CZ7 * O4Z = XZ * (CZ5 * O4Z) := by
      simp only [CZ7, CZ5, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = XZ * Z5 := by rw [C5_integer]
    _ = Z7 := C7_reduced
theorem C7_columns : C7 * O4 = Z7.map (Int.cast : ℤ → ℝ) := by
  rw [C7_cast, O4_cast, ← map_mul, C7_integer]
theorem C8_row0 : (fun j => ((2 : ℤ) • O4Z) 0 j) = Z8 0 := by decide +kernel
theorem C8_row1 : (fun j => ((2 : ℤ) • O4Z) 1 j) = Z8 1 := by decide +kernel
theorem C8_row2 : (fun j => ((2 : ℤ) • O4Z) 2 j) = Z8 2 := by decide +kernel
theorem C8_row3 : (fun j => ((2 : ℤ) • O4Z) 3 j) = Z8 3 := by decide +kernel
theorem C8_row4 : (fun j => ((2 : ℤ) • O4Z) 4 j) = Z8 4 := by decide +kernel
theorem C8_row5 : (fun j => ((2 : ℤ) • O4Z) 5 j) = Z8 5 := by decide +kernel
theorem C8_row6 : (fun j => ((2 : ℤ) • O4Z) 6 j) = Z8 6 := by decide +kernel
theorem C8_row7 : (fun j => ((2 : ℤ) • O4Z) 7 j) = Z8 7 := by decide +kernel
theorem C8_row8 : (fun j => ((2 : ℤ) • O4Z) 8 j) = Z8 8 := by decide +kernel
theorem C8_row9 : (fun j => ((2 : ℤ) • O4Z) 9 j) = Z8 9 := by decide +kernel
theorem C8_row10 : (fun j => ((2 : ℤ) • O4Z) 10 j) = Z8 10 := by decide +kernel
theorem C8_row11 : (fun j => ((2 : ℤ) • O4Z) 11 j) = Z8 11 := by decide +kernel
theorem C8_row12 : (fun j => ((2 : ℤ) • O4Z) 12 j) = Z8 12 := by decide +kernel
theorem C8_row13 : (fun j => ((2 : ℤ) • O4Z) 13 j) = Z8 13 := by decide +kernel
theorem C8_row14 : (fun j => ((2 : ℤ) • O4Z) 14 j) = Z8 14 := by decide +kernel
theorem C8_row15 : (fun j => ((2 : ℤ) • O4Z) 15 j) = Z8 15 := by decide +kernel
theorem C8_row16 : (fun j => ((2 : ℤ) • O4Z) 16 j) = Z8 16 := by decide +kernel
theorem C8_row17 : (fun j => ((2 : ℤ) • O4Z) 17 j) = Z8 17 := by decide +kernel
theorem C8_row18 : (fun j => ((2 : ℤ) • O4Z) 18 j) = Z8 18 := by decide +kernel
theorem C8_row19 : (fun j => ((2 : ℤ) • O4Z) 19 j) = Z8 19 := by decide +kernel
theorem C8_row20 : (fun j => ((2 : ℤ) • O4Z) 20 j) = Z8 20 := by decide +kernel
theorem C8_row21 : (fun j => ((2 : ℤ) • O4Z) 21 j) = Z8 21 := by decide +kernel
theorem C8_row22 : (fun j => ((2 : ℤ) • O4Z) 22 j) = Z8 22 := by decide +kernel
theorem C8_row23 : (fun j => ((2 : ℤ) • O4Z) 23 j) = Z8 23 := by decide +kernel
theorem C8_reduced : (2 : ℤ) • O4Z = Z8 := by
  funext i
  fin_cases i
  · exact C8_row0
  · exact C8_row1
  · exact C8_row2
  · exact C8_row3
  · exact C8_row4
  · exact C8_row5
  · exact C8_row6
  · exact C8_row7
  · exact C8_row8
  · exact C8_row9
  · exact C8_row10
  · exact C8_row11
  · exact C8_row12
  · exact C8_row13
  · exact C8_row14
  · exact C8_row15
  · exact C8_row16
  · exact C8_row17
  · exact C8_row18
  · exact C8_row19
  · exact C8_row20
  · exact C8_row21
  · exact C8_row22
  · exact C8_row23
theorem C8_integer : CZ8 * O4Z = Z8 := by
  simpa only [CZ8, Matrix.smul_mul, Matrix.one_mul] using C8_reduced
theorem C8_columns : C8 * O4 = Z8.map (Int.cast : ℤ → ℝ) := by
  rw [C8_cast, O4_cast, ← map_mul, C8_integer]
end CPhysZeroLowerCoefficients602
