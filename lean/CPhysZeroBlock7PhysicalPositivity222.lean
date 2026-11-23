import CPhysZeroEncodedBlock7Matching180
import CPhysZeroBlock7LowerMatching602
import KPhysZeroCertificateBlock7600
import CPhysZeroPhysicalScaledCongruence176
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlock7PhysicalPositivity222
theorem regionA (t : ℝ) (i j : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg7 i.val j.val) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (![20, 21, 22, 23] i) (![20, 21, 22, 23] j) := by
  fin_cases i <;> fin_cases j
  · exact CPhysZeroEncodedBlock7Matching180.eA_0_0 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_0_1 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_0_2 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_0_3 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_1_0 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_1_1 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_1_2 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_1_3 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_2_0 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_2_1 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_2_2 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_2_3 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_3_0 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_3_1 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_3_2 t
  · exact CPhysZeroEncodedBlock7Matching180.eA_3_3 t

theorem regionB (t : ℝ) (ht1 : t < 1) (i j : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg7 i.val (4 + j.val)) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (![20, 21, 22, 23] i) (![20, 21, 22, 23] j) := by
  fin_cases i <;> fin_cases j
  · exact CPhysZeroEncodedBlock7Matching180.eB_0_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_0_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_0_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_0_3 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_1_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_1_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_1_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_1_3 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_2_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_2_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_2_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_2_3 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_3_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_3_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_3_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eB_3_3 t ht1

theorem regionBt (t : ℝ) (ht1 : t < 1) (i j : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg7 (4 + j.val) i.val) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (![20, 21, 22, 23] i) (![20, 21, 22, 23] j) := by
  fin_cases i <;> fin_cases j
  · exact CPhysZeroEncodedBlock7Matching180.eBt_0_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_0_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_0_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_0_3 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_1_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_1_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_1_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_1_3 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_2_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_2_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_2_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_2_3 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_3_0 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_3_1 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_3_2 t ht1
  · exact CPhysZeroEncodedBlock7Matching180.eBt_3_3 t ht1
theorem literal_zero_block_7_physical_psd
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (x : Fin 8 → ℝ) :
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
  let κ : Fin 8 → Fin (24 + 24) := ![20, 21, 22, 23, 44, 45, 46, 47];
  0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
    (c • (S.transpose * E * S)) (κ a) (κ b) * x a * x b := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  have hZ : c • (S.transpose * E * S) =
      CPhysZeroPhysicalScaledCongruence176.block
        ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * k ^ 2) •
          Matrix.diagonal CPhysZeroCertificateBasis163.gammaR)
        ((-4 * ρ * (1 + t) ^ 2 * k ^ 2 / (1 - t)) •
          (CPhysZeroFixedCorrection169Application.evalMatrix t * D))
        ((-4 * ρ * (1 + t) ^ 2 * k ^ 2 / (1 - t)) •
          (CPhysZeroFixedCorrection169Application.evalMatrix t * D)).transpose
        (((1 - t) ^ 2)⁻¹ •
          (D * (O.transpose * ((8 * t ^ 2 * (1 - t ^ 2) ^ 2 * k ^ 2) • U) * O -
            (4 * (1 - t ^ 2) * k ^ 2 * ρ ^ 2) •
              (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
                CPhysZeroFixedCorrection169Application.evalMatrix t)) * D)) :=
    CPhysZeroPhysicalScaledCongruence176.literal_zero_scaled_coupled_matrix t ht0 ht1

  have hκL (i : Fin 4) : κ (Fin.castAdd 4 i) = Fin.castAdd 24 (![20, 21, 22, 23] i) := by
    fin_cases i <;> rfl
  have hκR (i : Fin 4) : κ (Fin.natAdd 4 i) = Fin.natAdd 24 (![20, 21, 22, 23] i) := by
    fin_cases i <;> rfl
  have hm (a b : Fin 8) : B557.pev (B557.pget BZB.P_zbg7 a.val b.val) t =
      (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
    induction a using Fin.addCases (n := 4) (m := 4) <;> rename_i i <;>
      induction b using Fin.addCases (n := 4) (m := 4) <;> rename_i j
    · rw [hZ, hκL, hκL]
      simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_left, Fin.coe_castAdd]
      exact regionA t i j
    · rw [hZ, hκL, hκR]
      simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_left, Fin.addCases_right,
        Fin.coe_castAdd, Fin.coe_natAdd]
      exact regionB t ht1 i j
    · rw [hZ, hκR, hκL]
      simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_left, Fin.addCases_right,
        Fin.coe_castAdd, Fin.coe_natAdd, Matrix.transpose_apply]
      exact regionBt t ht1 j i
    · exact CPhysZeroBlock7LowerMatching602.literal_encoded_zero_block_7_lower t ht0 ht1
        (Fin.natAdd 4 i) (Fin.natAdd 4 j) (by simp) (by simp)
  have hp := BZB.pos_zbg7 t ht0.le ht1.le x
  have hsum : (∑ a : Fin 8, ∑ b : Fin 8,
      B557.pev (B557.pget BZB.P_zbg7 a.val b.val) t * x a * x b) =
      (1600 : ℝ) * (∑ a : Fin 8, ∑ b : Fin 8,
        (c • (S.transpose * E * S)) (κ a) (κ b) * x a * x b) := by
    simp only [hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [hsum] at hp
  linarith

end CPhysZeroBlock7PhysicalPositivity222
