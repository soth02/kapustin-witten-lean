/-
Packet 096 -- discharging one family of block signs.

`PhysicalJoin096` leaves two hypothesis families.  This module shows the second
one (`hblocks`) is genuinely reachable from the accepted 095 consumer plus
literal entry identities, by discharging it for an arbitrary two-slot block:
given the four entry identities for that block, its quadratic form is
nonnegative with no further assumption.  The same shape applies to the four- and
six-slot blocks; only the two-slot case is proved here.
-/
import PhysicalJoin096

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPhysK2096

open Finset KWCoords096 KWMatrix062

/-- **Two-slot block sign, from the accepted 095 consumer.**  For any two
distinct column slots whose `T48ᵀ Kphys2 T48` restriction equals the accepted
`K2pair095 b`, the restricted quadratic form is nonnegative. -/
theorem pair_block_nonneg096 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 8)
    (u v : Fin 48) (huv : u ≠ v)
    (e00 : Kc096 (Kphys2_096 h) u u = KWRemaining095.K2pair095 b h 0 0)
    (e01 : Kc096 (Kphys2_096 h) u v = KWRemaining095.K2pair095 b h 0 1)
    (e10 : Kc096 (Kphys2_096 h) v u = KWRemaining095.K2pair095 b h 1 0)
    (e11 : Kc096 (Kphys2_096 h) v v = KWRemaining095.K2pair095 b h 1 1)
    (y : Fin 48 → ℝ) :
    0 ≤ ∑ a ∈ ({u, v} : Finset (Fin 48)), ∑ c ∈ ({u, v} : Finset (Fin 48)),
          y a * Kc096 (Kphys2_096 h) a c * y c := by
  have key := KWRemaining095.remaining2_psd095 b h h0 h1 ![y u, y v]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at key
  rw [Finset.sum_pair huv]
  rw [Finset.sum_pair huv, Finset.sum_pair huv]
  rw [e00, e01, e10, e11]
  linarith [key]

end KWPhysK2096
