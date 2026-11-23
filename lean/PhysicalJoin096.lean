/-
Packet 096 -- the tightened join.

`PhysicalK2Final096` states the join against an abstract column family.  This
module instantiates that transport with the ACCEPTED packet-062 coordinates,
using helper lane C's `CoordinatesAssembly096`, which checks entrywise that
`KWMatrix062.column062` is literally the frozen T48 column list and reuses the
accepted inverse theorems for surjectivity.

The effect is to remove four hypotheses (`col`, `toOrig`, `htoOrig`, `hsurj`,
`hsplit`) from the conditional statement.  What remains are two families of
ACTUAL entry identities about `Kphys2_096`:

  * `hcross` -- the 2096 cross-block entries of `T48ᵀ Kphys2 T48` vanish;
  * `hblocks` -- each of the 14 diagonal blocks is nonnegative.

Both are verified externally in `evidence/symcheck096.json` (as rational-function
identities, and via the accepted 094/095 signs) and remain open in Lean.
-/
import PhysicalK2Final096
import CoordinatesAssembly096

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPhysK2096

open Finset KWCoords096 KWMatrix062

/-- **P096, reduced to entry identities.**  For every interior height and every
real 48-vector, nonnegativity of the actual physical mode-two form follows from
the cross-block vanishing and the fourteen block signs alone.  The coordinate
transport, its surjectivity and the partition are fully discharged here from
accepted 062 and lane C. -/
theorem physicalK2_nonneg096_of_entries (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hcross : ∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (Kphys2_096 h) a b = 0)
    (hblocks : ∀ (y : Fin 48 → ℝ) (p : Fin 14),
        0 ≤ ∑ a ∈ blockFin096 blockOf062 p, ∑ b ∈ blockFin096 blockOf062 p,
              y a * Kc096 (Kphys2_096 h) a b * y b)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z := by
  have := physical_nonneg_of_blocks096 (Kphys2_096 h) blockOf062 hcross hblocks z
  simpa only [physForm096] using this

/-- The same statement with the block hypothesis phrased on the accepted
explicit block sets, which is the form the 094/095 consumers are applied in. -/
theorem physicalK2_nonneg096_of_blockSets (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hcross : ∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (Kphys2_096 h) a b = 0)
    (hblocks : ∀ (y : Fin 48 → ℝ) (p : Fin 14),
        0 ≤ ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
              y a * Kc096 (Kphys2_096 h) a b * y b)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z := by
  refine physicalK2_nonneg096_of_entries h h0 h1 hcross (fun y p => ?_) z
  rw [blockFin_eq_blockSet096 p]
  exact hblocks y p

end KWPhysK2096
