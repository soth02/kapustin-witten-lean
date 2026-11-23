import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroLowerPotentialClearing173
import B557Sound
import DZBg7P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace C602RestrictedActions
open CPhysZeroCertificateBasis163
noncomputable def idx (j : Fin 4) : Fin 24 := ⟨20+j.val, by omega⟩
noncomputable def CI : Matrix (Fin 24) (Fin 4) ℤ := fun i j => colsZ (idx j) i
noncomputable def CR : Matrix (Fin 24) (Fin 4) ℝ := fun i j => CPhysZeroFixedCorrection169Application.basis i (idx j)
noncomputable def XZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j => NxZ (slot i) (slot j) * (if fibre i = fibre j then 1 else 0)
noncomputable def YZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j => NwZ (slot i) (slot j) * (if fibre i = fibre j then 1 else 0)
noncomputable def LZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j => (if slot i = slot j then 1 else 0) * adTZ (fibre i) (fibre j)
noncomputable def adXZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,0,1],![0,0,0],![-1,0,0]]
noncomputable def adYZ : Matrix (Fin 3) (Fin 3) ℤ := ![![0,-1,0],![1,0,0],![0,0,0]]
noncomputable def K2Z : Matrix (Fin 8) (Fin 8) ℤ := sgnZ ![1,0,7,6,5,4,3,2] ![1,-1,1,1,-1,1,-1,-1]
noncomputable def VxyZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j => K0Z (slot i) (slot j) * adXZ (fibre i) (fibre j) + K1Z (slot i) (slot j) * adYZ (fibre i) (fibre j)
noncomputable def VTZ : Matrix (Fin 24) (Fin 24) ℤ := fun i j => K2Z (slot i) (slot j) * adTZ (fibre i) (fibre j)
theorem zmap_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin k) ℤ) :
  (A*B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply, Matrix.map_apply]
theorem CR_cast : CR = CI.map (Int.cast : ℤ → ℝ) := by
  change (fun i j => colsR (idx j) i) = (fun i j => ((colsZ (idx j) i : ℤ) : ℝ))
  rw [colsR_cast]
  rfl
theorem X_cast : X = XZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [X, kr, Nx_cast, Matrix.map_apply, XZ, Matrix.one_apply]
  split_ifs <;> simp
theorem Y_cast : Y = YZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [Y, kr, Nw_cast, Matrix.map_apply, YZ, Matrix.one_apply]
  split_ifs <;> simp
theorem L_cast : L = LZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [L, kr, adT_cast, Matrix.map_apply, LZ, Matrix.one_apply]
  split_ifs <;> simp
theorem adX_cast (i j : Fin 3) : adXf i j = ((adXZ i j : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [adXf, adXZ]
theorem adY_cast (i j : Fin 3) : adYf i j = ((adYZ i j : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [adYf, adYZ]
theorem K2_cast : Kmat2 = K2Z.map (Int.cast : ℤ → ℝ) := by
  unfold Kmat2 K2Z; rw [← signed_cast]
  simp only [comp_cons, comp_nil, Int.cast_one, Int.cast_neg]
theorem Vxy_cast : CPhysZeroCurrentDerivativeClearing168.Vxy = VxyZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [CPhysZeroCurrentDerivativeClearing168.Vxy, kr, K0_cast, K1_cast, adX_cast, adY_cast, VxyZ, Matrix.map_apply]
theorem VT_cast : CPhysZeroCurrentDerivativeClearing168.VT = VTZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [CPhysZeroCurrentDerivativeClearing168.VT, kr, K2_cast, adT_cast, VTZ, Matrix.map_apply]
noncomputable def A0 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![1, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -1],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![0, 0, 0, 0]]
theorem action0_Z : CI = A0 := by decide +kernel
noncomputable def A1 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, -2, 0, 0],
  ![0, 0, 0, 0]]
theorem action1_Z : YZ * CPhysZeroCertificateBasis163.G2Z * CI = A1 := by decide +kernel
noncomputable def A2 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -1],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -1],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, -1, 0, 0],
  ![0, 0, 0, 0]]
theorem action2_Z : YZ * LZ * CI = A2 := by decide +kernel
noncomputable def A3 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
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
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 2, 0, 0],
  ![0, 0, -2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -4],
  ![0, 0, 0, 0]]
theorem action3_Z : XZ * YZ * CPhysZeroCertificateBasis163.G2Z * CI = A3 := by decide +kernel
noncomputable def A4 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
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
  ![0, 1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -1],
  ![0, 0, 0, 0]]
theorem action4_Z : XZ * YZ * LZ * CI = A4 := by decide +kernel
noncomputable def A5 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -2],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![1, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 1, 0],
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![-1, 0, 0, 0],
  ![0, 0, 0, 0]]
theorem action5_Z : VxyZ * CI = A5 := by decide +kernel
noncomputable def A6 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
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
  ![0, 1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, -1],
  ![0, 0, 0, 0]]
theorem action6_Z : VTZ * CI = A6 := by decide +kernel
noncomputable def A7 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 2, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -1, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![1, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![1, 0, 0, 0],
  ![0, 0, 0, 2],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 0]]
theorem action7_Z : XZ * VxyZ * CI = A7 := by decide +kernel
noncomputable def A8 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, -1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 0, 0]]
theorem action8_Z : XZ * VTZ * CI = A8 := by decide +kernel
noncomputable def A9 : Matrix (Fin 24) (Fin 4) ℤ := ![![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 4],
  ![0, 0, 0, 0],
  ![0, 0, -2, 0],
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
  ![0, 0, 0, 4]]
theorem action9_Z : CPhysZeroCertificateBasis163.G2Z * CI = A9 := by decide +kernel
end C602RestrictedActions
