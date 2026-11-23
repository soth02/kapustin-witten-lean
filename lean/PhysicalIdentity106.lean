/-
Packet 106, helper lane A (target B5-S, normalization step).

This module contains NO new mathematics.  It is the pure composition of two
already-accepted unconditional exports:

* `KWProfileFinal090.physical_profile_energy090` -- the ORIGINAL physical pair
  energy `E085` of an actual core pair at radius `r` equals `2 * π` times the
  Lebesgue integral of the signed matrix profile density over `Set.Ioo 0 1`;
* `KWEndpoint105.actual_density_integral105` (fourth clause) -- that same
  profile-density integral splits as the reduced square integral plus the
  potential integral, over the same interval, with no added premise.

The result is the normalized high-mode identity consumed by B5-S: the physical
energy is `2 * π` times (square integral + potential integral), on exactly the
hypotheses `PairCore084 q`, `0 < r`, `(2 : ℤ) ≤ n`, `Mode084 n q r`.

Every integral below is a Lebesgue `volume` integral over `Set.Ioo (0:ℝ) 1`.

Argument-order note (recorded before dispatch): 090 takes `(p) (hp) (m) (r) (hr)
(hm)` while 105 takes `(n) (q) (r) (hq) (hr) (hn) (hm)`.
-/
import DensityEndpoint105
import ProfileFinal090

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace KWHighIdentity106

/-- **P106, lane A.**  The normalized physical identity: for an actual core pair
`q` carrying integer winding `n ≥ 2` at physical sampling radius `r > 0`, the
original two-graph energy `E085` equals `2 * π` times the sum of the reduced
square integral and the potential integral over the open height interval. -/
theorem physical_square_potential106 (n : ℤ) (q : KWInteger084.Pair084)
    (hq : KWInteger084.PairCore084 q) (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n)
    (hm : KWInteger084.Mode084 n q r) :
    KWEnergy085.E085 q hq r hr
      = (2 * Real.pi) *
        ((∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.square103 q r h)
          + ∫ h in Set.Ioo (0:ℝ) 1, KWPotentialIntegral101.potential101 n q r h) := by
  rw [KWProfileFinal090.physical_profile_energy090 q hq n r hr hm,
      (KWEndpoint105.actual_density_integral105 n q r hq hr hn hm).2.2.2]

end KWHighIdentity106

end

#check @KWHighIdentity106.physical_square_potential106
#print axioms KWHighIdentity106.physical_square_potential106
