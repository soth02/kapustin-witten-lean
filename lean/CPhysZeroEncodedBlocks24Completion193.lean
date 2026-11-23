import ZP2Partial
import L193B2x22
import L193B2x23
import L193B2x32
import L193B2x33
import L193B4x22
import L193B4x23
import L193B4x32
import L193B4x33
import ZP2Expansion
import ZP2RowShadow
import ZP2Reduced
import DZBg2P
import DZBg4P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlocks24Completion193

theorem literal_encoded_zero_block_2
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
    ![6, 7, 30, 31];
  B557.pev (B557.pget BZB.P_zbg2 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  rcases Nat.lt_or_ge a.val 2 with ha | ha
  · exact ZP2Partial.literal_encoded_zero_block_2_upper_cross t ht0 ht1 a b (Or.inl ha)
  rcases Nat.lt_or_ge b.val 2 with hb | hb
  · exact ZP2Partial.literal_encoded_zero_block_2_upper_cross t ht0 ht1 a b (Or.inr hb)
  change B557.pev (B557.pget BZB.P_zbg2 a.val b.val) t =
    1600 * ZP2Reduced.actual t (κ a) (κ b)
  rw [ZP2Reduced.actual_reduction t ht0 ht1]
  fin_cases a <;> fin_cases b
  all_goals try (exact absurd ha (by decide))
  all_goals try (exact absurd hb (by decide))
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_2_22 t ht1
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_2_23 t ht1
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_2_32 t ht1
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_2_33 t ht1

theorem literal_encoded_zero_block_4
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
    ![12, 13, 36, 37];
  B557.pev (B557.pget BZB.P_zbg4 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  rcases Nat.lt_or_ge a.val 2 with ha | ha
  · exact ZP2Partial.literal_encoded_zero_block_4_upper_cross t ht0 ht1 a b (Or.inl ha)
  rcases Nat.lt_or_ge b.val 2 with hb | hb
  · exact ZP2Partial.literal_encoded_zero_block_4_upper_cross t ht0 ht1 a b (Or.inr hb)
  change B557.pev (B557.pget BZB.P_zbg4 a.val b.val) t =
    1600 * ZP2Reduced.actual t (κ a) (κ b)
  rw [ZP2Reduced.actual_reduction t ht0 ht1]
  fin_cases a <;> fin_cases b
  all_goals try (exact absurd ha (by decide))
  all_goals try (exact absurd hb (by decide))
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_4_22 t ht1
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_4_23 t ht1
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_4_32 t ht1
  · exact CPhysZeroBlocks24LowerAlgebra193.encoded_4_33 t ht1

end CPhysZeroEncodedBlocks24Completion193
