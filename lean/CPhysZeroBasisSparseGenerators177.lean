import CPhysZeroFixedCorrection169Application
import CPhysZeroCertificateBasis163
set_option autoImplicit false
open KWCPhys363 CPhysZeroCertificateBasis163
open scoped Matrix BigOperators
namespace CPhysZeroBasisSparseGenerators177
abbrev Z24 := Matrix (Fin 24) (Fin 24) ℤ
noncomputable def K2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  sgnZ ![1,0,7,6,5,4,3,2] ![1,-1,1,1,-1,1,-1,-1]
noncomputable def adXZ : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0,0,1], ![0,0,0], ![-1,0,0]]
noncomputable def adYZ : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0,-1,0], ![1,0,0], ![0,0,0]]
noncomputable def krZ (B : Matrix (Fin 8) (Fin 8) ℤ)
    (D : Matrix (Fin 3) (Fin 3) ℤ) : Z24 :=
  fun i k => B (slot i) (slot k) * D (fibre i) (fibre k)
noncomputable def XZ : Z24 := krZ NxZ 1
noncomputable def TxZ : Z24 := krZ K0Z adXZ + krZ K1Z adYZ
noncomputable def TtZ : Z24 := krZ K2Z adTZ

theorem K2_cast : Kmat2 = K2Z.map (Int.cast : ℤ → ℝ) := by
  unfold Kmat2 K2Z; rw [← signed_cast]
  simp only [comp_cons, comp_nil, Int.cast_one, Int.cast_neg]
theorem adX_cast (a b : Fin 3) : adXf a b = ((adXZ a b : ℤ) : ℝ) := by
  fin_cases a <;> fin_cases b <;> simp [adXf, adXZ]
theorem adY_cast (a b : Fin 3) : adYf a b = ((adYZ a b : ℤ) : ℝ) := by
  fin_cases a <;> fin_cases b <;> simp [adYf, adYZ]
theorem basis_cast : CPhysZeroFixedCorrection169Application.basis =
    OZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [CPhysZeroFixedCorrection169Application.basis, OZ, Matrix.map_apply,
    colsR_cast, Function.comp_apply]
theorem X_cast : X = XZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [X, XZ, kr, krZ, Nx_cast, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem Tx_cast : kr Kmat0 adXf + kr Kmat1 adYf =
    TxZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [TxZ, kr, krZ, K0_cast, K1_cast, adX_cast, adY_cast, Matrix.map_apply]
theorem Tt_cast : kr Kmat2 adT = TtZ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [TtZ, kr, krZ, K2_cast, adT_cast, Matrix.map_apply]
theorem congruence_cast (B : Z24) :
    CPhysZeroFixedCorrection169Application.basis.transpose * B.map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis =
    (OZ.transpose * B * OZ).map (Int.cast : ℤ → ℝ) := by
  rw [basis_cast, map_mul_cast, map_mul_cast]
  rfl
theorem X_row_00 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 0 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 0 j = 0 := by decide +kernel
theorem X_row_01 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 1 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 1 j = 0 := by decide +kernel
theorem X_row_02 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 2 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 2 j = 0 := by decide +kernel
theorem X_row_03 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 3 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 3 j = 0 := by decide +kernel
theorem X_row_04 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 4 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 4 j = 0 := by decide +kernel
theorem X_row_05 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 5 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 5 j = 0 := by decide +kernel
theorem X_row_06 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 6 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 6 j = 0 := by decide +kernel
theorem X_row_07 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 7 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 7 j = 0 := by decide +kernel
theorem X_row_08 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 8 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 8 j = 0 := by decide +kernel
theorem X_row_09 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 9 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 9 j = 0 := by decide +kernel
theorem X_row_10 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 10 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 10 j = 0 := by decide +kernel
theorem X_row_11 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 11 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 11 j = 0 := by decide +kernel
theorem X_row_12 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 12 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 12 j = 0 := by decide +kernel
theorem X_row_13 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 13 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 13 j = 0 := by decide +kernel
theorem X_row_14 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 14 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 14 j = 0 := by decide +kernel
theorem X_row_15 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 15 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 15 j = 0 := by decide +kernel
theorem X_row_16 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 16 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 16 j = 0 := by decide +kernel
theorem X_row_17 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 17 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 17 j = 0 := by decide +kernel
theorem X_row_18 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 18 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 18 j = 0 := by decide +kernel
theorem X_row_19 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 19 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 19 j = 0 := by decide +kernel
theorem X_row_20 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 20 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 20 j = 0 := by decide +kernel
theorem X_row_21 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 21 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 21 j = 0 := by decide +kernel
theorem X_row_22 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 22 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 22 j = 0 := by decide +kernel
theorem X_row_23 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 23 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * XZ * OZ) 23 j = 0 := by decide +kernel
theorem X_crosszero_Z (i j : Fin 24)
    (hij : CPhysZeroFixedCorrection169Application.blockIndex i ≠
      CPhysZeroFixedCorrection169Application.blockIndex j) :
    (OZ.transpose * XZ * OZ) i j = 0 := by
  fin_cases i
  · exact X_row_00 j hij
  · exact X_row_01 j hij
  · exact X_row_02 j hij
  · exact X_row_03 j hij
  · exact X_row_04 j hij
  · exact X_row_05 j hij
  · exact X_row_06 j hij
  · exact X_row_07 j hij
  · exact X_row_08 j hij
  · exact X_row_09 j hij
  · exact X_row_10 j hij
  · exact X_row_11 j hij
  · exact X_row_12 j hij
  · exact X_row_13 j hij
  · exact X_row_14 j hij
  · exact X_row_15 j hij
  · exact X_row_16 j hij
  · exact X_row_17 j hij
  · exact X_row_18 j hij
  · exact X_row_19 j hij
  · exact X_row_20 j hij
  · exact X_row_21 j hij
  · exact X_row_22 j hij
  · exact X_row_23 j hij
theorem Tx_row_00 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 0 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 0 j = 0 := by decide +kernel
theorem Tx_row_01 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 1 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 1 j = 0 := by decide +kernel
theorem Tx_row_02 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 2 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 2 j = 0 := by decide +kernel
theorem Tx_row_03 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 3 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 3 j = 0 := by decide +kernel
theorem Tx_row_04 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 4 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 4 j = 0 := by decide +kernel
theorem Tx_row_05 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 5 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 5 j = 0 := by decide +kernel
theorem Tx_row_06 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 6 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 6 j = 0 := by decide +kernel
theorem Tx_row_07 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 7 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 7 j = 0 := by decide +kernel
theorem Tx_row_08 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 8 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 8 j = 0 := by decide +kernel
theorem Tx_row_09 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 9 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 9 j = 0 := by decide +kernel
theorem Tx_row_10 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 10 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 10 j = 0 := by decide +kernel
theorem Tx_row_11 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 11 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 11 j = 0 := by decide +kernel
theorem Tx_row_12 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 12 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 12 j = 0 := by decide +kernel
theorem Tx_row_13 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 13 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 13 j = 0 := by decide +kernel
theorem Tx_row_14 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 14 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 14 j = 0 := by decide +kernel
theorem Tx_row_15 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 15 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 15 j = 0 := by decide +kernel
theorem Tx_row_16 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 16 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 16 j = 0 := by decide +kernel
theorem Tx_row_17 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 17 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 17 j = 0 := by decide +kernel
theorem Tx_row_18 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 18 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 18 j = 0 := by decide +kernel
theorem Tx_row_19 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 19 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 19 j = 0 := by decide +kernel
theorem Tx_row_20 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 20 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 20 j = 0 := by decide +kernel
theorem Tx_row_21 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 21 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 21 j = 0 := by decide +kernel
theorem Tx_row_22 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 22 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 22 j = 0 := by decide +kernel
theorem Tx_row_23 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 23 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TxZ * OZ) 23 j = 0 := by decide +kernel
theorem Tx_crosszero_Z (i j : Fin 24)
    (hij : CPhysZeroFixedCorrection169Application.blockIndex i ≠
      CPhysZeroFixedCorrection169Application.blockIndex j) :
    (OZ.transpose * TxZ * OZ) i j = 0 := by
  fin_cases i
  · exact Tx_row_00 j hij
  · exact Tx_row_01 j hij
  · exact Tx_row_02 j hij
  · exact Tx_row_03 j hij
  · exact Tx_row_04 j hij
  · exact Tx_row_05 j hij
  · exact Tx_row_06 j hij
  · exact Tx_row_07 j hij
  · exact Tx_row_08 j hij
  · exact Tx_row_09 j hij
  · exact Tx_row_10 j hij
  · exact Tx_row_11 j hij
  · exact Tx_row_12 j hij
  · exact Tx_row_13 j hij
  · exact Tx_row_14 j hij
  · exact Tx_row_15 j hij
  · exact Tx_row_16 j hij
  · exact Tx_row_17 j hij
  · exact Tx_row_18 j hij
  · exact Tx_row_19 j hij
  · exact Tx_row_20 j hij
  · exact Tx_row_21 j hij
  · exact Tx_row_22 j hij
  · exact Tx_row_23 j hij
theorem Tt_row_00 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 0 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 0 j = 0 := by decide +kernel
theorem Tt_row_01 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 1 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 1 j = 0 := by decide +kernel
theorem Tt_row_02 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 2 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 2 j = 0 := by decide +kernel
theorem Tt_row_03 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 3 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 3 j = 0 := by decide +kernel
theorem Tt_row_04 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 4 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 4 j = 0 := by decide +kernel
theorem Tt_row_05 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 5 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 5 j = 0 := by decide +kernel
theorem Tt_row_06 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 6 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 6 j = 0 := by decide +kernel
theorem Tt_row_07 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 7 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 7 j = 0 := by decide +kernel
theorem Tt_row_08 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 8 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 8 j = 0 := by decide +kernel
theorem Tt_row_09 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 9 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 9 j = 0 := by decide +kernel
theorem Tt_row_10 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 10 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 10 j = 0 := by decide +kernel
theorem Tt_row_11 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 11 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 11 j = 0 := by decide +kernel
theorem Tt_row_12 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 12 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 12 j = 0 := by decide +kernel
theorem Tt_row_13 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 13 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 13 j = 0 := by decide +kernel
theorem Tt_row_14 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 14 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 14 j = 0 := by decide +kernel
theorem Tt_row_15 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 15 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 15 j = 0 := by decide +kernel
theorem Tt_row_16 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 16 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 16 j = 0 := by decide +kernel
theorem Tt_row_17 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 17 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 17 j = 0 := by decide +kernel
theorem Tt_row_18 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 18 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 18 j = 0 := by decide +kernel
theorem Tt_row_19 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 19 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 19 j = 0 := by decide +kernel
theorem Tt_row_20 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 20 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 20 j = 0 := by decide +kernel
theorem Tt_row_21 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 21 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 21 j = 0 := by decide +kernel
theorem Tt_row_22 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 22 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 22 j = 0 := by decide +kernel
theorem Tt_row_23 : ∀ j : Fin 24,
    CPhysZeroFixedCorrection169Application.blockIndex 23 ≠
      CPhysZeroFixedCorrection169Application.blockIndex j →
    (OZ.transpose * TtZ * OZ) 23 j = 0 := by decide +kernel
theorem Tt_crosszero_Z (i j : Fin 24)
    (hij : CPhysZeroFixedCorrection169Application.blockIndex i ≠
      CPhysZeroFixedCorrection169Application.blockIndex j) :
    (OZ.transpose * TtZ * OZ) i j = 0 := by
  fin_cases i
  · exact Tt_row_00 j hij
  · exact Tt_row_01 j hij
  · exact Tt_row_02 j hij
  · exact Tt_row_03 j hij
  · exact Tt_row_04 j hij
  · exact Tt_row_05 j hij
  · exact Tt_row_06 j hij
  · exact Tt_row_07 j hij
  · exact Tt_row_08 j hij
  · exact Tt_row_09 j hij
  · exact Tt_row_10 j hij
  · exact Tt_row_11 j hij
  · exact Tt_row_12 j hij
  · exact Tt_row_13 j hij
  · exact Tt_row_14 j hij
  · exact Tt_row_15 j hij
  · exact Tt_row_16 j hij
  · exact Tt_row_17 j hij
  · exact Tt_row_18 j hij
  · exact Tt_row_19 j hij
  · exact Tt_row_20 j hij
  · exact Tt_row_21 j hij
  · exact Tt_row_22 j hij
  · exact Tt_row_23 j hij
theorem literal_X_crosszero
    (i j : Fin 24)
    (hij : CPhysZeroFixedCorrection169Application.blockIndex i ≠
      CPhysZeroFixedCorrection169Application.blockIndex j) :
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let B : Mat24 := X;
  (O.transpose * B * O) i j = 0 := by
  dsimp only
  rw [X_cast, congruence_cast]
  change (((OZ.transpose * XZ * OZ) i j : ℤ) : ℝ) = 0
  rw [X_crosszero_Z i j hij, Int.cast_zero]
theorem literal_Tx_crosszero
    (i j : Fin 24)
    (hij : CPhysZeroFixedCorrection169Application.blockIndex i ≠
      CPhysZeroFixedCorrection169Application.blockIndex j) :
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let B : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
  (O.transpose * B * O) i j = 0 := by
  dsimp only
  rw [Tx_cast, congruence_cast]
  change (((OZ.transpose * TxZ * OZ) i j : ℤ) : ℝ) = 0
  rw [Tx_crosszero_Z i j hij, Int.cast_zero]
theorem literal_Tt_crosszero
    (i j : Fin 24)
    (hij : CPhysZeroFixedCorrection169Application.blockIndex i ≠
      CPhysZeroFixedCorrection169Application.blockIndex j) :
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let B : Mat24 := kr Kmat2 adT;
  (O.transpose * B * O) i j = 0 := by
  dsimp only
  rw [Tt_cast, congruence_cast]
  change (((OZ.transpose * TtZ * OZ) i j : ℤ) : ℝ) = 0
  rw [Tt_crosszero_Z i j hij, Int.cast_zero]
end CPhysZeroBasisSparseGenerators177
