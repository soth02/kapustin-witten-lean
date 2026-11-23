import CPhysZeroEncodedBlock3Entries180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock3Matching180
open CPhysZeroEncodedBlock3Entries180

theorem literal_encoded_zero_block_3_upper_cross
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 8) (hab : a.val < 4 ∨ b.val < 4) :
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
  let κ : Fin 8 → Fin (24 + 24) :=
    ![8, 9, 10, 11, 32, 33, 34, 35];
  B557.pev (B557.pget BZB.P_zbg3 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  change B557.pev (B557.pget BZB.P_zbg3 a.val b.val) t =
    (1600:ℝ)*physical t (k3 a) (k3 b)
  rw [physical_eq_reduced t ht0 ht1]
  fin_cases a <;> fin_cases b
  · exact entry_3_0_0 t ht0 ht1
  · exact entry_3_0_1 t ht0 ht1
  · exact entry_3_0_2 t ht0 ht1
  · exact entry_3_0_3 t ht0 ht1
  · exact entry_3_0_4 t ht0 ht1
  · exact entry_3_0_5 t ht0 ht1
  · exact entry_3_0_6 t ht0 ht1
  · exact entry_3_0_7 t ht0 ht1
  · exact entry_3_1_0 t ht0 ht1
  · exact entry_3_1_1 t ht0 ht1
  · exact entry_3_1_2 t ht0 ht1
  · exact entry_3_1_3 t ht0 ht1
  · exact entry_3_1_4 t ht0 ht1
  · exact entry_3_1_5 t ht0 ht1
  · exact entry_3_1_6 t ht0 ht1
  · exact entry_3_1_7 t ht0 ht1
  · exact entry_3_2_0 t ht0 ht1
  · exact entry_3_2_1 t ht0 ht1
  · exact entry_3_2_2 t ht0 ht1
  · exact entry_3_2_3 t ht0 ht1
  · exact entry_3_2_4 t ht0 ht1
  · exact entry_3_2_5 t ht0 ht1
  · exact entry_3_2_6 t ht0 ht1
  · exact entry_3_2_7 t ht0 ht1
  · exact entry_3_3_0 t ht0 ht1
  · exact entry_3_3_1 t ht0 ht1
  · exact entry_3_3_2 t ht0 ht1
  · exact entry_3_3_3 t ht0 ht1
  · exact entry_3_3_4 t ht0 ht1
  · exact entry_3_3_5 t ht0 ht1
  · exact entry_3_3_6 t ht0 ht1
  · exact entry_3_3_7 t ht0 ht1
  · exact entry_3_4_0 t ht0 ht1
  · exact entry_3_4_1 t ht0 ht1
  · exact entry_3_4_2 t ht0 ht1
  · exact entry_3_4_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · exact entry_3_5_0 t ht0 ht1
  · exact entry_3_5_1 t ht0 ht1
  · exact entry_3_5_2 t ht0 ht1
  · exact entry_3_5_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · exact entry_3_6_0 t ht0 ht1
  · exact entry_3_6_1 t ht0 ht1
  · exact entry_3_6_2 t ht0 ht1
  · exact entry_3_6_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · exact entry_3_7_0 t ht0 ht1
  · exact entry_3_7_1 t ht0 ht1
  · exact entry_3_7_2 t ht0 ht1
  · exact entry_3_7_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab

theorem literal_encoded_zero_block_5_upper_cross
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 8) (hab : a.val < 4 ∨ b.val < 4) :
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
  let κ : Fin 8 → Fin (24 + 24) :=
    ![14, 15, 16, 17, 38, 39, 40, 41];
  B557.pev (B557.pget BZB.P_zbg5 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  change B557.pev (B557.pget BZB.P_zbg5 a.val b.val) t =
    (1600:ℝ)*physical t (k5 a) (k5 b)
  rw [physical_eq_reduced t ht0 ht1]
  fin_cases a <;> fin_cases b
  · exact entry_5_0_0 t ht0 ht1
  · exact entry_5_0_1 t ht0 ht1
  · exact entry_5_0_2 t ht0 ht1
  · exact entry_5_0_3 t ht0 ht1
  · exact entry_5_0_4 t ht0 ht1
  · exact entry_5_0_5 t ht0 ht1
  · exact entry_5_0_6 t ht0 ht1
  · exact entry_5_0_7 t ht0 ht1
  · exact entry_5_1_0 t ht0 ht1
  · exact entry_5_1_1 t ht0 ht1
  · exact entry_5_1_2 t ht0 ht1
  · exact entry_5_1_3 t ht0 ht1
  · exact entry_5_1_4 t ht0 ht1
  · exact entry_5_1_5 t ht0 ht1
  · exact entry_5_1_6 t ht0 ht1
  · exact entry_5_1_7 t ht0 ht1
  · exact entry_5_2_0 t ht0 ht1
  · exact entry_5_2_1 t ht0 ht1
  · exact entry_5_2_2 t ht0 ht1
  · exact entry_5_2_3 t ht0 ht1
  · exact entry_5_2_4 t ht0 ht1
  · exact entry_5_2_5 t ht0 ht1
  · exact entry_5_2_6 t ht0 ht1
  · exact entry_5_2_7 t ht0 ht1
  · exact entry_5_3_0 t ht0 ht1
  · exact entry_5_3_1 t ht0 ht1
  · exact entry_5_3_2 t ht0 ht1
  · exact entry_5_3_3 t ht0 ht1
  · exact entry_5_3_4 t ht0 ht1
  · exact entry_5_3_5 t ht0 ht1
  · exact entry_5_3_6 t ht0 ht1
  · exact entry_5_3_7 t ht0 ht1
  · exact entry_5_4_0 t ht0 ht1
  · exact entry_5_4_1 t ht0 ht1
  · exact entry_5_4_2 t ht0 ht1
  · exact entry_5_4_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · exact entry_5_5_0 t ht0 ht1
  · exact entry_5_5_1 t ht0 ht1
  · exact entry_5_5_2 t ht0 ht1
  · exact entry_5_5_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · exact entry_5_6_0 t ht0 ht1
  · exact entry_5_6_1 t ht0 ht1
  · exact entry_5_6_2 t ht0 ht1
  · exact entry_5_6_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · exact entry_5_7_0 t ht0 ht1
  · exact entry_5_7_1 t ht0 ht1
  · exact entry_5_7_2 t ht0 ht1
  · exact entry_5_7_3 t ht0 ht1
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab
  · norm_num at hab

end CPhysZeroEncodedBlock3Matching180
