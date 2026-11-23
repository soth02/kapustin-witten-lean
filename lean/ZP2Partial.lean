import ZP2UpperCross
import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroLowerPotentialClearing173
import B557Sound
import DZBg2P
import DZBg4P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace ZP2Partial
theorem literal_encoded_zero_block_2_upper_cross
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 4) (hab : a.val < 2 ∨ b.val < 2) :
  let ρ : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  let Qp : Mat24 := fun i j => deriv (fun u : ℝ =>
    CPhysZeroFixedCorrection169Application.fixedQ u i j) h;
  let E : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroCoupledBlockExpansion578.coupled
      (((99 / 100 : ℝ) * p h) • (1 : Mat24))
      (CPhysZeroFixedCorrection169Application.fixedQ h) (U - Qp);
  let S : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroPhysicalScaledCongruence176.block
      ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D));
  let c : ℝ := 2 * ρ ^ 2 * (1 + t) ^ 2 * k ^ 2;
  let κ : Fin 4 → Fin (24 + 24) :=
    ![6, 7, 30, 31];
  B557.pev (B557.pget BZB.P_zbg2 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  change B557.pev (B557.pget BZB.P_zbg2 a.val b.val) t =
    1600 * ZP2Reduced.actual t (κ a) (κ b)
  rw [ZP2Reduced.actual_reduction t ht0 ht1]
  fin_cases a <;> fin_cases b
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_00 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_01 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_02 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_03 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_10 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_11 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_12 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_13 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_20 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_21 t ht1
  · norm_num at hab
  · norm_num at hab
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_30 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_2_31 t ht1
  · norm_num at hab
  · norm_num at hab
theorem literal_encoded_zero_block_4_upper_cross
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 4) (hab : a.val < 2 ∨ b.val < 2) :
  let ρ : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  let Qp : Mat24 := fun i j => deriv (fun u : ℝ =>
    CPhysZeroFixedCorrection169Application.fixedQ u i j) h;
  let E : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroCoupledBlockExpansion578.coupled
      (((99 / 100 : ℝ) * p h) • (1 : Mat24))
      (CPhysZeroFixedCorrection169Application.fixedQ h) (U - Qp);
  let S : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroPhysicalScaledCongruence176.block
      ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D));
  let c : ℝ := 2 * ρ ^ 2 * (1 + t) ^ 2 * k ^ 2;
  let κ : Fin 4 → Fin (24 + 24) :=
    ![12, 13, 36, 37];
  B557.pev (B557.pget BZB.P_zbg4 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  change B557.pev (B557.pget BZB.P_zbg4 a.val b.val) t =
    1600 * ZP2Reduced.actual t (κ a) (κ b)
  rw [ZP2Reduced.actual_reduction t ht0 ht1]
  fin_cases a <;> fin_cases b
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_00 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_01 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_02 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_03 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_10 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_11 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_12 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_13 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_20 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_21 t ht1
  · norm_num at hab
  · norm_num at hab
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_30 t ht1
  · exact CPhysZeroEncodedBlock2Matching180.encoded_4_31 t ht1
  · norm_num at hab
  · norm_num at hab
end ZP2Partial
