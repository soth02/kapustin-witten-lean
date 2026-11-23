import CPhysZeroEncodedBlock1Matching180
import CPhysZeroCertificateBlock1600
import CPhysZeroPartitionFinite191
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks16PhysicalPositivity222
open CPhysZeroPartitionFinite191

noncomputable def kappa16 : Fin 8 → Fin (24 + 24) :=
  ![4, 5, 28, 29, 18, 19, 42, 43]

theorem kappa16_left (a : Fin 4) :
    kappa16 (Fin.castAdd 4 a) = kappa1 a := by
  fin_cases a <;> rfl

theorem kappa16_right (a : Fin 4) :
    kappa16 (Fin.natAdd 4 a) = kappa6 a := by
  fin_cases a <;> rfl

theorem quadratic_split (Z : Matrix (Fin (24+24)) (Fin (24+24)) ℝ)
    (off16 : ∀ a b, Z (kappa1 a) (kappa6 b) = 0)
    (off61 : ∀ a b, Z (kappa6 a) (kappa1 b) = 0)
    (x : Fin 8 → ℝ) :
    (∑ a : Fin 8, ∑ b : Fin 8, Z (kappa16 a) (kappa16 b) * x a * x b) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        Z (kappa1 a) (kappa1 b) * x (Fin.castAdd 4 a) * x (Fin.castAdd 4 b)) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        Z (kappa6 a) (kappa6 b) * x (Fin.natAdd 4 a) * x (Fin.natAdd 4 b)) := by
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [Fin.sum_univ_add (a := 4) (b := 4), kappa16_left, kappa16_right, off16, off61,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]

theorem literal_zero_blocks_16_physical_psd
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
  let κ : Fin 8 → Fin (24 + 24) := ![4, 5, 28, 29, 18, 19, 42, 43];
  0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
    (c • (S.transpose * E * S)) (κ a) (κ b) * x a * x b := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  let Z : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := c • (S.transpose * E * S)
  have match1 (a b : Fin 4) :
      B557.pev (B557.pget BZB.P_zbg1 a.val b.val) t =
        (1600 : ℝ) * Z (kappa1 a) (kappa1 b) :=
    CPhysZeroEncodedBlock1Matching180.literal_encoded_zero_block_1 t ht0 ht1 a b
  have match6 (a b : Fin 4) :
      B557.pev (B557.pget BZB.P_zbg6 a.val b.val) t =
        (1600 : ℝ) * Z (kappa6 a) (kappa6 b) :=
    CPhysZeroEncodedBlock1Matching180.literal_encoded_zero_block_6 t ht0 ht1 a b
  have hp1 := BZB.pos_zbg1 t ht0.le ht1.le (fun a => x (Fin.castAdd 4 a))
  have hp6 := BZB.pos_zbg6 t ht0.le ht1.le (fun a => x (Fin.natAdd 4 a))
  simp only [match1, mul_assoc, ← Finset.mul_sum] at hp1
  simp only [match6, mul_assoc, ← Finset.mul_sum] at hp6
  have q1 : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      Z (kappa1 a) (kappa1 b) * x (Fin.castAdd 4 a) * x (Fin.castAdd 4 b) := by
    simp only [mul_assoc]
    linarith only [hp1]
  have q6 : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      Z (kappa6 a) (kappa6 b) * x (Fin.natAdd 4 a) * x (Fin.natAdd 4 b) := by
    simp only [mul_assoc]
    linarith only [hp6]
  have sep (i j : Fin (24+24)) (hij : tag i ≠ tag j) : Z i j = 0 :=
    CPhysZeroScaledFullSeparation185.literal_zero_scaled_full_separation t ht0 ht1 i j hij
  have off16 (a b : Fin 4) : Z (kappa1 a) (kappa6 b) = 0 :=
    sep _ _ (by rw [tag_kappa1, tag_kappa6]; decide)
  have off61 (a b : Fin 4) : Z (kappa6 a) (kappa1 b) = 0 :=
    sep _ _ (by rw [tag_kappa6, tag_kappa1]; decide)
  change 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, Z (kappa16 a) (kappa16 b) * x a * x b
  rw [quadratic_split Z off16 off61 x]
  exact add_nonneg q1 q6
end CPhysZeroBlocks16PhysicalPositivity222
