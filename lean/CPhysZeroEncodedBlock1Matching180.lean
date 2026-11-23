import CPhysZeroEncodedBlock1UpperCross180
import CPhysZeroEncodedBlock1Lower180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock1Matching180
open CPhysZeroFixedCorrection169Application

theorem model_encoded_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) (a b : Fin 4) :
  B557.pev (B557.pget BZB.P_zbg1 a.val b.val) t = 1600 * model t (![4,5,28,29] a) (![4,5,28,29] b) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  fin_cases a <;> fin_cases b
  · change B557.pev (B557.pget BZB.P_zbg1 0 0) t = 1600 * upper t 4 4
    exact encoded_upper_1_0_0 t
  · change B557.pev (B557.pget BZB.P_zbg1 0 1) t = 1600 * upper t 4 5
    exact encoded_upper_1_0_1 t
  · change B557.pev (B557.pget BZB.P_zbg1 0 2) t = 1600 * cross t 4 4
    exact encoded_cross_1_0_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 0 3) t = 1600 * cross t 4 5
    exact encoded_cross_1_0_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 1 0) t = 1600 * upper t 5 4
    exact encoded_upper_1_1_0 t
  · change B557.pev (B557.pget BZB.P_zbg1 1 1) t = 1600 * upper t 5 5
    exact encoded_upper_1_1_1 t
  · change B557.pev (B557.pget BZB.P_zbg1 1 2) t = 1600 * cross t 5 4
    exact encoded_cross_1_1_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 1 3) t = 1600 * cross t 5 5
    exact encoded_cross_1_1_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 2 0) t = 1600 * cross t 4 4
    exact encoded_cross_1_0_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 2 1) t = 1600 * cross t 5 4
    exact encoded_cross_1_1_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 2 2) t = 1600 * lower t 4 4
    exact encoded_lower_1_0_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 2 3) t = 1600 * lower t 4 5
    exact encoded_lower_1_0_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 3 0) t = 1600 * cross t 4 5
    exact encoded_cross_1_0_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 3 1) t = 1600 * cross t 5 5
    exact encoded_cross_1_1_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 3 2) t = 1600 * lower t 5 4
    exact encoded_lower_1_1_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg1 3 3) t = 1600 * lower t 5 5
    exact encoded_lower_1_1_1 t hm

theorem model_encoded_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) (a b : Fin 4) :
  B557.pev (B557.pget BZB.P_zbg6 a.val b.val) t = 1600 * model t (![18,19,42,43] a) (![18,19,42,43] b) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  fin_cases a <;> fin_cases b
  · change B557.pev (B557.pget BZB.P_zbg6 0 0) t = 1600 * upper t 18 18
    exact encoded_upper_6_0_0 t
  · change B557.pev (B557.pget BZB.P_zbg6 0 1) t = 1600 * upper t 18 19
    exact encoded_upper_6_0_1 t
  · change B557.pev (B557.pget BZB.P_zbg6 0 2) t = 1600 * cross t 18 18
    exact encoded_cross_6_0_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 0 3) t = 1600 * cross t 18 19
    exact encoded_cross_6_0_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 1 0) t = 1600 * upper t 19 18
    exact encoded_upper_6_1_0 t
  · change B557.pev (B557.pget BZB.P_zbg6 1 1) t = 1600 * upper t 19 19
    exact encoded_upper_6_1_1 t
  · change B557.pev (B557.pget BZB.P_zbg6 1 2) t = 1600 * cross t 19 18
    exact encoded_cross_6_1_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 1 3) t = 1600 * cross t 19 19
    exact encoded_cross_6_1_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 2 0) t = 1600 * cross t 18 18
    exact encoded_cross_6_0_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 2 1) t = 1600 * cross t 19 18
    exact encoded_cross_6_1_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 2 2) t = 1600 * lower t 18 18
    exact encoded_lower_6_0_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 2 3) t = 1600 * lower t 18 19
    exact encoded_lower_6_0_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 3 0) t = 1600 * cross t 18 19
    exact encoded_cross_6_0_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 3 1) t = 1600 * cross t 19 19
    exact encoded_cross_6_1_1 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 3 2) t = 1600 * lower t 19 18
    exact encoded_lower_6_1_0 t hm
  · change B557.pev (B557.pget BZB.P_zbg6 3 3) t = 1600 * lower t 19 19
    exact encoded_lower_6_1_1 t hm
theorem literal_encoded_zero_block_1
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 4) :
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
    ![4, 5, 28, 29];
  B557.pev (B557.pget BZB.P_zbg1 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  have hz := actual_to_model t ht0 ht1
  change c • (S.transpose * E * S) = model t at hz
  rw [hz]
  exact model_encoded_1 t ht0 ht1 a b
theorem literal_encoded_zero_block_6
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 4) :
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
    ![18, 19, 42, 43];
  B557.pev (B557.pget BZB.P_zbg6 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  have hz := actual_to_model t ht0 ht1
  change c • (S.transpose * E * S) = model t at hz
  rw [hz]
  exact model_encoded_6 t ht0 ht1 a b
end CPhysZeroEncodedBlock1Matching180
