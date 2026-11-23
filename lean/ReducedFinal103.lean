/-
Packet 103 -- **P103, unconditional.**

The hypotheses are EXACTLY the frozen originals: a core pair `PairCore084 q`,
a positive radius `0 < r`, an integer mode `2 ≤ n`, and the integer all-angle
mode law `Mode084 n q r`.  No supplied Picone identity, integrability, R clause,
density identity, boundary limit, positivity or `ClassT` premise survives.

All four integrals are Lebesgue `volume` integrals over `I101 = Set.Ioo 0 1`;
every finite sum is the literal unweighted `Fin 24` sum.

This module does NOT claim `reduced103 = profileDensity090` pointwise, nor
`∫ reduced103 = E085`.  The missing current derivative and the later integral
transport are separate, still-open obligations.
-/
import ReducedJoin103
import PiconeCoordinates103
import RawPotential103

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

namespace KWReducedFinal103

open KWInteger084
open KWPotentialIntegral101
open KWReduced103

/-- **P103.**  Derivative, raw potential, reduced density and Picone square are
all integrable on `Ioo 0 1`; the reduced integral splits exactly as
`square + potential101`; and `square + margin101` is a lower bound for it. -/
theorem actual_reduced_integral103 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    IntegrableOn (derivative103 q r) I101
    ∧ IntegrableOn (rawPotential103 n q r) I101
    ∧ IntegrableOn (reduced103 n q r) I101
    ∧ IntegrableOn (square103 q r) I101
    ∧ (∫ h in I101, reduced103 n q r h)
        = (∫ h in I101, square103 q r h) + ∫ h in I101, potential101 n q r h
    ∧ (∫ h in I101, square103 q r h) + (∫ h in I101, margin101 n q r h)
        ≤ ∫ h in I101, reduced103 n q r h := by
  obtain ⟨hDint, hSint, hPic⟩ :=
    KWPiconeCoord103.picone_coordinates103 n q hq r hr hn hm
  obtain ⟨hRint, hRaw⟩ :=
    KWRawPotential103.raw_potential_integral103 n q hq r hr hn hm
  obtain ⟨hPint, hMint, hLow⟩ :=
    KWPotentialClosed102.actual_potential_integral102 n q hq r hr hn hm
  exact KWReducedJoin103.reduced_join103 n q r hDint hSint hPic hRint hRaw hPint hMint hLow

/-- **Required export.**  The reduced angular integral is nonnegative. -/
theorem actual_reduced_nonneg103 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    0 ≤ ∫ h in I101, reduced103 n q r h := by
  obtain ⟨-, -, -, -, hid, -⟩ := actual_reduced_integral103 n q hq r hr hn hm
  have hmeas : MeasurableSet I101 := measurableSet_Ioo
  have hsq : 0 ≤ ∫ h in I101, square103 q r h := by
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with h hh
    exact square_nonneg103 q r hh
  have hpot : 0 ≤ ∫ h in I101, potential101 n q r h :=
    KWPotentialClosed102.actual_potential_integral_nonneg102 n q hq r hr hn hm
  rw [hid]
  linarith

end KWReducedFinal103

#check @KWReducedFinal103.actual_reduced_integral103
#check @KWReducedFinal103.actual_reduced_nonneg103
#print axioms KWReducedFinal103.actual_reduced_integral103
#print axioms KWReducedFinal103.actual_reduced_nonneg103
