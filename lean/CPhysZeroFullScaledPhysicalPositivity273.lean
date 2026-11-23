import CPhysZeroBlocks35PhysicalPositivity273
import CPhysZeroBlock0PhysicalPositivity222
import CPhysZeroBlock7PhysicalPositivity222
import CPhysZeroBlocks16PhysicalPositivity222
import CPhysZeroBlocks24PhysicalPositivity221
import CPhysZeroScaledQuadraticPartition191
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroFullScaledPhysicalPositivity273

noncomputable def kappa24 : Fin 8 → Fin (24 + 24) :=
  ![6, 7, 30, 31, 12, 13, 36, 37]

theorem kappa24_left (a : Fin 4) :
    kappa24 (Fin.castAdd 4 a) = CPhysZeroPartitionFinite191.kappa2 a := by
  fin_cases a <;> rfl

theorem kappa24_right (a : Fin 4) :
    kappa24 (Fin.natAdd 4 a) = CPhysZeroPartitionFinite191.kappa4 a := by
  fin_cases a <;> rfl

theorem quadratic_split_24 (Z : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (off24 : ∀ a b, Z (CPhysZeroPartitionFinite191.kappa2 a) (CPhysZeroPartitionFinite191.kappa4 b) = 0)
    (off42 : ∀ a b, Z (CPhysZeroPartitionFinite191.kappa4 a) (CPhysZeroPartitionFinite191.kappa2 b) = 0)
    (x : Fin 8 → ℝ) :
    (∑ a : Fin 8, ∑ b : Fin 8, Z (kappa24 a) (kappa24 b) * x a * x b) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        Z (CPhysZeroPartitionFinite191.kappa2 a) (CPhysZeroPartitionFinite191.kappa2 b) *
          x (Fin.castAdd 4 a) * x (Fin.castAdd 4 b)) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        Z (CPhysZeroPartitionFinite191.kappa4 a) (CPhysZeroPartitionFinite191.kappa4 b) *
          x (Fin.natAdd 4 a) * x (Fin.natAdd 4 b)) := by
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [Fin.sum_univ_add (a := 4) (b := 4), kappa24_left, kappa24_right, off24, off42,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]

theorem literal_zero_full_scaled_physical_psd
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (x : Fin (24 + 24) → ℝ) :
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
  0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24),
    (c • (S.transpose * E * S)) i j * x i * x j := by
  intro ρ k h O D Rh Kp V U Qp E S c
  let Z : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := c • (S.transpose * E * S)
  let κ0 : Fin 8 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa0
  let κ1 : Fin 4 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa1
  let κ2 : Fin 4 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa2
  let κ3 : Fin 8 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa3
  let κ4 : Fin 4 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa4
  let κ5 : Fin 8 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa5
  let κ6 : Fin 4 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa6
  let κ7 : Fin 8 → Fin (24 + 24) := CPhysZeroPartitionFinite191.kappa7
  have hpart :
      (∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), (1600 : ℝ) * Z i j * x i * x j) =
        (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (κ0 a) (κ0 b) * x (κ0 a) * x (κ0 b)) +
        (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (κ1 a) (κ1 b) * x (κ1 a) * x (κ1 b)) +
        (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (κ2 a) (κ2 b) * x (κ2 a) * x (κ2 b)) +
        (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (κ3 a) (κ3 b) * x (κ3 a) * x (κ3 b)) +
        (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (κ4 a) (κ4 b) * x (κ4 a) * x (κ4 b)) +
        (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (κ5 a) (κ5 b) * x (κ5 a) * x (κ5 b)) +
        (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (κ6 a) (κ6 b) * x (κ6 a) * x (κ6 b)) +
        (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (κ7 a) (κ7 b) * x (κ7 a) * x (κ7 b)) :=
    CPhysZeroScaledQuadraticPartition191.literal_zero_scaled_quadratic_partition t ht0 ht1 x
  have h0 : 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, Z (κ0 a) (κ0 b) * x (κ0 a) * x (κ0 b) :=
    CPhysZeroBlock0PhysicalPositivity222.literal_zero_block_0_physical_psd
      t ht0 ht1 (fun a => x (κ0 a))
  have h3 : 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, Z (κ3 a) (κ3 b) * x (κ3 a) * x (κ3 b) :=
    CPhysZeroBlocks35PhysicalPositivity273.literal_zero_block_3_physical_psd
      t ht0 ht1 (fun a => x (κ3 a))
  have h5 : 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, Z (κ5 a) (κ5 b) * x (κ5 a) * x (κ5 b) :=
    CPhysZeroBlocks35PhysicalPositivity273.literal_zero_block_5_physical_psd
      t ht0 ht1 (fun a => x (κ5 a))
  have h7 : 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, Z (κ7 a) (κ7 b) * x (κ7 a) * x (κ7 b) :=
    CPhysZeroBlock7PhysicalPositivity222.literal_zero_block_7_physical_psd
      t ht0 ht1 (fun a => x (κ7 a))
  have sep (i j : Fin (24 + 24))
      (hij : CPhysZeroPartitionFinite191.tag i ≠ CPhysZeroPartitionFinite191.tag j) :
      Z i j = 0 :=
    CPhysZeroScaledFullSeparation185.literal_zero_scaled_full_separation t ht0 ht1 i j hij
  have off16 (a b : Fin 4) : Z (κ1 a) (κ6 b) = 0 :=
    sep _ _ (by rw [CPhysZeroPartitionFinite191.tag_kappa1,
      CPhysZeroPartitionFinite191.tag_kappa6]; decide)
  have off61 (a b : Fin 4) : Z (κ6 a) (κ1 b) = 0 :=
    sep _ _ (by rw [CPhysZeroPartitionFinite191.tag_kappa6,
      CPhysZeroPartitionFinite191.tag_kappa1]; decide)
  have off24 (a b : Fin 4) : Z (κ2 a) (κ4 b) = 0 :=
    sep _ _ (by rw [CPhysZeroPartitionFinite191.tag_kappa2,
      CPhysZeroPartitionFinite191.tag_kappa4]; decide)
  have off42 (a b : Fin 4) : Z (κ4 a) (κ2 b) = 0 :=
    sep _ _ (by rw [CPhysZeroPartitionFinite191.tag_kappa4,
      CPhysZeroPartitionFinite191.tag_kappa2]; decide)
  let x16 : Fin (4 + 4) → ℝ := Fin.addCases (fun a => x (κ1 a)) (fun a => x (κ6 a))
  have h16_raw : 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
      Z (CPhysZeroBlocks16PhysicalPositivity222.kappa16 a)
        (CPhysZeroBlocks16PhysicalPositivity222.kappa16 b) * x16 a * x16 b :=
    CPhysZeroBlocks16PhysicalPositivity222.literal_zero_blocks_16_physical_psd t ht0 ht1 x16
  rw [CPhysZeroBlocks16PhysicalPositivity222.quadratic_split Z off16 off61 x16] at h16_raw
  have h16 : 0 ≤
      (∑ a : Fin 4, ∑ b : Fin 4, Z (κ1 a) (κ1 b) * x (κ1 a) * x (κ1 b)) +
      (∑ a : Fin 4, ∑ b : Fin 4, Z (κ6 a) (κ6 b) * x (κ6 a) * x (κ6 b)) := by
    simpa only [x16, Fin.addCases_left, Fin.addCases_right] using h16_raw
  let x24 : Fin (4 + 4) → ℝ := Fin.addCases (fun a => x (κ2 a)) (fun a => x (κ4 a))
  have h24_raw : 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
      Z (kappa24 a) (kappa24 b) * x24 a * x24 b :=
    CPhysZeroBlocks24PhysicalPositivity221.literal_zero_blocks_24_physical_psd t ht0 ht1 x24
  rw [quadratic_split_24 Z off24 off42 x24] at h24_raw
  have h24 : 0 ≤
      (∑ a : Fin 4, ∑ b : Fin 4, Z (κ2 a) (κ2 b) * x (κ2 a) * x (κ2 b)) +
      (∑ a : Fin 4, ∑ b : Fin 4, Z (κ4 a) (κ4 b) * x (κ4 a) * x (κ4 b)) := by
    simpa only [x24, Fin.addCases_left, Fin.addCases_right] using h24_raw
  simp only [mul_assoc, ← Finset.mul_sum] at hpart h0 h3 h5 h7 h16 h24
  change 0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), Z i j * x i * x j
  simp only [mul_assoc]
  linarith only [hpart, h0, h3, h5, h7, h16, h24]

end CPhysZeroFullScaledPhysicalPositivity273
