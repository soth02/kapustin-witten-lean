import CPhysZeroEncodedBlocks24Completion193
import CPhysZeroCertificateBlock2600
import CPhysZeroPartitionFinite191
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlocks24PhysicalPositivity221

/-- Nonnegativity of the actual scaled physical quadratic form restricted to blocks 2 and 4 (κ = kappa2 ++ kappa4). -/
theorem literal_zero_blocks_24_physical_psd
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (x : Fin 8 → ℝ) :
    let κ : Fin 8 → Fin (24 + 24) :=
      ![6, 7, 30, 31, 12, 13, 36, 37];
    0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
      ZP2Reduced.actual t (κ a) (κ b) * x a * x b := by
  intro κ
  -- zero mixed rectangles: accepted Z48 full separation, block tags decided
  have z : ∀ i j : Fin (24 + 24),
      CPhysZeroPartitionFinite191.tag i ≠ CPhysZeroPartitionFinite191.tag j →
      ZP2Reduced.actual t i j = 0 := fun i j hij =>
    CPhysZeroScaledFullSeparation185.literal_zero_scaled_full_separation t ht0 ht1 i j hij
  -- block 2: accepted encoded PSD + accepted ZC24 entry identities
  let k2 : Fin 4 → Fin (24 + 24) := ![6, 7, 30, 31]
  let x2 : Fin 4 → ℝ := ![x 0, x 1, x 2, x 3]
  have e2 : ∀ a b : Fin 4, B557.pev (B557.pget BZB.P_zbg2 a.val b.val) t =
      1600 * ZP2Reduced.actual t (k2 a) (k2 b) := fun a b =>
    CPhysZeroEncodedBlocks24Completion193.literal_encoded_zero_block_2 t ht0 ht1 a b
  have q2 : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      1600 * ZP2Reduced.actual t (k2 a) (k2 b) * x2 a * x2 b := by
    have h := BZB.pos_zbg2 t ht0.le ht1.le x2
    simpa only [e2] using h
  -- block 4
  let k4 : Fin 4 → Fin (24 + 24) := ![12, 13, 36, 37]
  let x4 : Fin 4 → ℝ := ![x 4, x 5, x 6, x 7]
  have e4 : ∀ a b : Fin 4, B557.pev (B557.pget BZB.P_zbg4 a.val b.val) t =
      1600 * ZP2Reduced.actual t (k4 a) (k4 b) := fun a b =>
    CPhysZeroEncodedBlocks24Completion193.literal_encoded_zero_block_4 t ht0 ht1 a b
  have q4 : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      1600 * ZP2Reduced.actual t (k4 a) (k4 b) * x4 a * x4 b := by
    have h := BZB.pos_zbg4 t ht0.le ht1.le x4
    simpa only [e4] using h
  -- evaluate the finite index maps
  have hk0 : κ 0 = 6 := rfl
  have hk1 : κ 1 = 7 := rfl
  have hk2 : κ 2 = 30 := rfl
  have hk3 : κ 3 = 31 := rfl
  have hk4 : κ 4 = 12 := rfl
  have hk5 : κ 5 = 13 := rfl
  have hk6 : κ 6 = 36 := rfl
  have hk7 : κ 7 = 37 := rfl
  have h20 : k2 0 = 6 := rfl
  have h21 : k2 1 = 7 := rfl
  have h22 : k2 2 = 30 := rfl
  have h23 : k2 3 = 31 := rfl
  have h40 : k4 0 = 12 := rfl
  have h41 : k4 1 = 13 := rfl
  have h42 : k4 2 = 36 := rfl
  have h43 : k4 3 = 37 := rfl
  have y20 : x2 0 = x 0 := rfl
  have y21 : x2 1 = x 1 := rfl
  have y22 : x2 2 = x 2 := rfl
  have y23 : x2 3 = x 3 := rfl
  have y40 : x4 0 = x 4 := rfl
  have y41 : x4 1 = x 5 := rfl
  have y42 : x4 2 = x 6 := rfl
  have y43 : x4 3 = x 7 := rfl
  simp only [Fin.sum_univ_four, h20, h21, h22, h23, y20, y21, y22, y23] at q2
  simp only [Fin.sum_univ_four, h40, h41, h42, h43, y40, y41, y42, y43] at q4
  simp only [Fin.sum_univ_eight, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7]
  rw [z 6 12 (by decide),
      z 12 6 (by decide),
      z 6 13 (by decide),
      z 13 6 (by decide),
      z 6 36 (by decide),
      z 36 6 (by decide),
      z 6 37 (by decide),
      z 37 6 (by decide),
      z 7 12 (by decide),
      z 12 7 (by decide),
      z 7 13 (by decide),
      z 13 7 (by decide),
      z 7 36 (by decide),
      z 36 7 (by decide),
      z 7 37 (by decide),
      z 37 7 (by decide),
      z 30 12 (by decide),
      z 12 30 (by decide),
      z 30 13 (by decide),
      z 13 30 (by decide),
      z 30 36 (by decide),
      z 36 30 (by decide),
      z 30 37 (by decide),
      z 37 30 (by decide),
      z 31 12 (by decide),
      z 12 31 (by decide),
      z 31 13 (by decide),
      z 13 31 (by decide),
      z 31 36 (by decide),
      z 36 31 (by decide),
      z 31 37 (by decide),
      z 37 31 (by decide)]
  linarith

end CPhysZeroBlocks24PhysicalPositivity221
