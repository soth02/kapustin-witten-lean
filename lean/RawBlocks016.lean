/-
Packet 016 -- `RawBlocks016`: the ACTUAL raw-matrix content of this packet.

A general cross-support sparse contraction for `B012` (independent index tuples
on the two sides), the four `R096` entries that pair the `E0` column against the
`FI-A` paired column, and both ORDERED cross-block pairings of those two blocks.
Each entry is a nonzero Laurent expression in `(h, s)`; the pairing vanishes only
through `s ^ 2 = 1 - h ^ 2`, so this is a real curve cancellation, not a formal
zero.  A nonzero finite-vector fixture is included: generic finite algebra, NOT
an admitted physical field.
-/
import Basis016

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRawBlocks016

open KWZeroRaw012 KWPhysK2096

/-- General cross-support sparse contraction: the same proof shape as the
accepted `KWZeroRaw012.B012_quad`, with an INDEPENDENT index tuple on the right. -/
theorem B012_quad_cross (h : ℝ) (a b p q a' b' p' q' : Fin 24)
    (c1 c2 c3 c4 d1 d2 d3 d4 : ℝ) :
    B012 h (quad012 a b p q c1 c2 c3 c4) (quad012 a' b' p' q' d1 d2 d3 d4)
      = c1 * (d1 * R096 h a a' + d2 * R096 h a b' + d3 * R096 h a p' + d4 * R096 h a q')
      + c2 * (d1 * R096 h b a' + d2 * R096 h b b' + d3 * R096 h b p' + d4 * R096 h b q')
      + c3 * (d1 * R096 h p a' + d2 * R096 h p b' + d3 * R096 h p p' + d4 * R096 h p q')
      + c4 * (d1 * R096 h q a' + d2 * R096 h q b' + d3 * R096 h q p' + d4 * R096 h q q') := by
  unfold B012
  have inner : ∀ i : Fin 24,
      (∑ j : Fin 24, quad012 a b p q c1 c2 c3 c4 i * R096 h i j
          * quad012 a' b' p' q' d1 d2 d3 d4 j)
        = quad012 a b p q c1 c2 c3 c4 i
          * (d1 * R096 h i a' + d2 * R096 h i b' + d3 * R096 h i p' + d4 * R096 h i q') := by
    intro i
    rw [sum_mul_quad (fun j => quad012 a b p q c1 c2 c3 c4 i * R096 h i j) a' b' p' q' d1 d2 d3 d4]
    ring
  rw [Finset.sum_congr rfl (fun i _ => inner i),
    sum_quad_mul (fun i => d1 * R096 h i a' + d2 * R096 h i b' + d3 * R096 h i p' + d4 * R096 h i q')
      a b p q c1 c2 c3 c4]

/-! ### Literal `R096` entries, through the ACCEPTED 098 bridge -/

theorem Rent_0_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii0 ii4 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_0_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii0 ii8 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_0_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii0 ii10 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_0_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii0 ii14 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_4_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii0 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_8_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii0 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

/-! ### Both ORDERED cross-block pairings `E0` against the `FI-A` column `e4 + e8` -/

theorem cross_E0_FIA1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii0 ii0 ii0 ii0 1 0 0 0) (quad012 ii4 ii8 ii10 ii14 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  rw [B012_quad_cross h ii0 ii0 ii0 ii0 ii4 ii8 ii10 ii14 1 0 0 0 1 1 0 0,
    Rent_0_4 h h0 h1, Rent_0_8 h h0 h1, Rent_0_10 h h0 h1, Rent_0_14 h h0 h1]
  field_simp
  linear_combination hs

theorem cross_FIA1_E0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii4 ii8 ii10 ii14 1 1 0 0) (quad012 ii0 ii0 ii0 ii0 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  rw [B012_quad_cross h ii4 ii8 ii10 ii14 ii0 ii0 ii0 ii0 1 1 0 0 1 0 0 0,
    Rent_4_0 h h0 h1, Rent_8_0 h h0 h1]
  field_simp
  linear_combination hs

end KWRawBlocks016
