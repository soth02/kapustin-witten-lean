import CPhysZeroEncodedBlock3Partial180
import CPhysZeroBlock35LowerMatching192
import CPhysZeroCertificateBlocks35Adoption273
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks35PhysicalPositivity273

noncomputable def kappa3_full : Fin 8 → Fin (24 + 24) :=
  ![8, 9, 10, 11, 32, 33, 34, 35]

noncomputable def kappa5_full : Fin 8 → Fin (24 + 24) :=
  ![14, 15, 16, 17, 38, 39, 40, 41]

noncomputable def kappa3_lower : Fin 4 → Fin (24 + 24) :=
  ![32, 33, 34, 35]

noncomputable def kappa5_lower : Fin 4 → Fin (24 + 24) :=
  ![38, 39, 40, 41]

theorem kappa3_lower_sub (a : Fin 8) (ha : 4 ≤ a.val) :
    kappa3_lower ⟨a.val - 4, by omega⟩ = kappa3_full a := by
  fin_cases a <;> first | exact absurd ha (by decide) | (dsimp at ha; omega) | rfl

theorem kappa5_lower_sub (a : Fin 8) (ha : 4 ≤ a.val) :
    kappa5_lower ⟨a.val - 4, by omega⟩ = kappa5_full a := by
  fin_cases a <;> first | exact absurd ha (by decide) | (dsimp at ha; omega) | rfl

theorem block_3_first_cross_entry (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg3 0 4) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t 8 32 := by
  exact CPhysZeroEncodedBlock3Matching180.literal_encoded_zero_block_3_upper_cross
    t ht0 ht1 0 4 (Or.inl (by decide))

theorem block_5_first_cross_entry (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg5 0 4) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t 14 38 := by
  exact CPhysZeroEncodedBlock3Matching180.literal_encoded_zero_block_5_upper_cross
    t ht0 ht1 0 4 (Or.inl (by decide))

theorem block_3_lower_5_5_entry (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg3 5 5) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t 33 33 := by
  exact (CPhysZeroBlock35LowerMatching192.literal_zero_block35_value_entries t ht0 ht1 1 1).1

theorem block_5_lower_5_5_entry (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg5 5 5) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t 39 39 := by
  exact (CPhysZeroBlock35LowerMatching192.literal_zero_block35_value_entries t ht0 ht1 1 1).2

theorem local_match_block_3 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Fin 8) :
    B557.pev (B557.pget BZB.P_zbg3 a.val b.val) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t
        (kappa3_full a) (kappa3_full b) := by
  by_cases hab : a.val < 4 ∨ b.val < 4
  · exact CPhysZeroEncodedBlock3Matching180.literal_encoded_zero_block_3_upper_cross
      t ht0 ht1 a b hab
  · have ha : 4 ≤ a.val := by omega
    have hb : 4 ≤ b.val := by omega
    let i : Fin 4 := ⟨a.val - 4, by omega⟩
    let j : Fin 4 := ⟨b.val - 4, by omega⟩
    have hlow := (CPhysZeroBlock35LowerMatching192.literal_zero_block35_value_entries
      t ht0 ht1 i j).1
    change B557.pev (B557.pget BZB.P_zbg3 (4 + (a.val - 4)) (4 + (b.val - 4))) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t
        (kappa3_lower i) (kappa3_lower j) at hlow
    have ha_eq : 4 + (a.val - 4) = a.val := by omega
    have hb_eq : 4 + (b.val - 4) = b.val := by omega
    rw [ha_eq, hb_eq, kappa3_lower_sub a ha, kappa3_lower_sub b hb] at hlow
    exact hlow

theorem local_match_block_5 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Fin 8) :
    B557.pev (B557.pget BZB.P_zbg5 a.val b.val) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t
        (kappa5_full a) (kappa5_full b) := by
  by_cases hab : a.val < 4 ∨ b.val < 4
  · exact CPhysZeroEncodedBlock3Matching180.literal_encoded_zero_block_5_upper_cross
      t ht0 ht1 a b hab
  · have ha : 4 ≤ a.val := by omega
    have hb : 4 ≤ b.val := by omega
    let i : Fin 4 := ⟨a.val - 4, by omega⟩
    let j : Fin 4 := ⟨b.val - 4, by omega⟩
    have hlow := (CPhysZeroBlock35LowerMatching192.literal_zero_block35_value_entries
      t ht0 ht1 i j).2
    change B557.pev (B557.pget BZB.P_zbg5 (4 + (a.val - 4)) (4 + (b.val - 4))) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t
        (kappa5_lower i) (kappa5_lower j) at hlow
    have ha_eq : 4 + (a.val - 4) = a.val := by omega
    have hb_eq : 4 + (b.val - 4) = b.val := by omega
    rw [ha_eq, hb_eq, kappa5_lower_sub a ha, kappa5_lower_sub b hb] at hlow
    exact hlow

theorem literal_zero_block_3_physical_psd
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
  let κ : Fin 8 → Fin (24 + 24) := ![8, 9, 10, 11, 32, 33, 34, 35];
  0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
    (c • (S.transpose * E * S)) (κ a) (κ b) * x a * x b := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  let Z : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := c • (S.transpose * E * S)
  have hmatch (a b : Fin 8) :
      B557.pev (B557.pget BZB.P_zbg3 a.val b.val) t =
        (1600 : ℝ) * Z (κ a) (κ b) :=
    local_match_block_3 t ht0 ht1 a b
  have hp3 := BZB.pos_zbg3 t ht0.le ht1.le x
  simp only [hmatch, mul_assoc, ← Finset.mul_sum] at hp3
  change 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, Z (κ a) (κ b) * x a * x b
  simp only [mul_assoc]
  linarith only [hp3]

theorem literal_zero_block_5_physical_psd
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
  let κ : Fin 8 → Fin (24 + 24) := ![14, 15, 16, 17, 38, 39, 40, 41];
  0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
    (c • (S.transpose * E * S)) (κ a) (κ b) * x a * x b := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  let Z : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := c • (S.transpose * E * S)
  have hmatch (a b : Fin 8) :
      B557.pev (B557.pget BZB.P_zbg5 a.val b.val) t =
        (1600 : ℝ) * Z (κ a) (κ b) :=
    local_match_block_5 t ht0 ht1 a b
  have hp5 := BZB.pos_zbg5 t ht0.le ht1.le x
  simp only [hmatch, mul_assoc, ← Finset.mul_sum] at hp5
  change 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, Z (κ a) (κ b) * x a * x b
  simp only [mul_assoc]
  linarith only [hp5]
end CPhysZeroBlocks35PhysicalPositivity273
