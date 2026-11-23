/-
Packet 103 -- parent-owned HYPOTHESIS-FIRST integral cancellation.

Every supplier conclusion is an EXPLICIT hypothesis here, so this module
compiles while lanes A and B are still running.  `ReducedFinal103` discharges
each hypothesis from the accepted objects; nothing in this file is assumed in
the final export.

The whole content is: `∫ derivative = ∫ square + 2∫mass` (Picone, lane A) and
`∫ rawPotential = ∫ potential - 2∫mass` (lane B) add to
`∫ reduced = ∫ square + ∫ potential`; the two mass terms cancel.  The lower
bound then follows from `∫ margin ≤ ∫ potential` (accepted 102).
-/
import ReducedData103

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

namespace KWReducedJoin103

open KWInteger084
open KWPotentialIntegral101
open KWReduced103

variable (n : ℤ) (q : Pair084) (r : ℝ)

/-- `reduced103` IS the sum of its two named pieces. -/
theorem reduced_eq103 : reduced103 n q r = fun h => derivative103 q r h + rawPotential103 n q r h :=
  rfl

/-- **The integral cancellation, hypothesis-first.**  Lane A supplies
`hDint`, `hSint`, `hPic`; lane B supplies `hRint`, `hRaw`; accepted 102
supplies `hPint`, `hMint`, `hLow`.  No other premise appears. -/
theorem reduced_join103
    (hDint : IntegrableOn (derivative103 q r) I101)
    (hSint : IntegrableOn (square103 q r) I101)
    (hPic : (∫ h in I101, derivative103 q r h)
      = (∫ h in I101, square103 q r h) + 2 * ∫ h in I101, mass101 q r h)
    (hRint : IntegrableOn (rawPotential103 n q r) I101)
    (hRaw : (∫ h in I101, rawPotential103 n q r h)
      = (∫ h in I101, potential101 n q r h) - 2 * ∫ h in I101, mass101 q r h)
    (hPint : IntegrableOn (potential101 n q r) I101)
    (hMint : IntegrableOn (margin101 n q r) I101)
    (hLow : (∫ h in I101, margin101 n q r h) ≤ ∫ h in I101, potential101 n q r h) :
    IntegrableOn (derivative103 q r) I101
    ∧ IntegrableOn (rawPotential103 n q r) I101
    ∧ IntegrableOn (reduced103 n q r) I101
    ∧ IntegrableOn (square103 q r) I101
    ∧ (∫ h in I101, reduced103 n q r h)
        = (∫ h in I101, square103 q r h) + ∫ h in I101, potential101 n q r h
    ∧ (∫ h in I101, square103 q r h) + (∫ h in I101, margin101 n q r h)
        ≤ ∫ h in I101, reduced103 n q r h := by
  have hredI : IntegrableOn (reduced103 n q r) I101 := by
    rw [reduced_eq103]
    exact hDint.add hRint
  have hsum : (∫ h in I101, reduced103 n q r h)
      = (∫ h in I101, derivative103 q r h) + ∫ h in I101, rawPotential103 n q r h := by
    rw [reduced_eq103]
    exact MeasureTheory.integral_add hDint hRint
  have hid : (∫ h in I101, reduced103 n q r h)
      = (∫ h in I101, square103 q r h) + ∫ h in I101, potential101 n q r h := by
    rw [hsum, hPic, hRaw]; ring
  exact ⟨hDint, hRint, hredI, hSint, hid, by rw [hid]; linarith⟩

end KWReducedJoin103

#check @KWReducedJoin103.reduced_eq103
#check @KWReducedJoin103.reduced_join103
#print axioms KWReducedJoin103.reduced_join103
