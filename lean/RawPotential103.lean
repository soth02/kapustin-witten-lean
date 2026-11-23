/-
Packet 103, Lane B -- the RAW angular potential against the accepted 101/102
potential objects (namespace `KWRawPotential103`).

  1. `rawPotential_eq103` : pointwise, with NO hypotheses,
       rawPotential103 n q r h = potential101 n q r h - 2 * mass101 q r h
     (the `+2` of `potential101` is exactly the `2 * mass101` correction).
  2/3. `raw_potential_integral103` : on `I101 = Set.Ioo 0 1` with Lebesgue
     `volume`, the raw potential is integrable and its integral is the
     potential integral minus `2 *` the mass integral.

Suppliers used, read-only: `KWPotentialIntegral101.potential_split101`,
`KWPotentialIntegral101.mass_integrable101`,
`KWPotentialClosed102.actual_potential_integral102`.
-/
import ReducedData103

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWRawPotential103

open KWInteger084
open KWPotentialIntegral101

/-- **Lane B target 1.**  Pointwise, with no hypotheses at all: the RAW
potential is the `101` potential minus twice the unweighted mass. -/
theorem rawPotential_eq103 (n : ℤ) (q : Pair084) (r h : ℝ) :
    KWReduced103.rawPotential103 n q r h
      = KWPotentialIntegral101.potential101 n q r h
        - 2 * KWPotentialIntegral101.mass101 q r h := by
  unfold KWReduced103.rawPotential103
  rw [KWPotentialIntegral101.potential_split101]
  ring

/-- **Lane B targets 2 and 3.**  The RAW potential is integrable on `I101` and
its integral is the potential integral minus `2 *` the mass integral. -/
theorem raw_potential_integral103 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (KWReduced103.rawPotential103 n q r) KWPotentialIntegral101.I101
    ∧ (∫ h in KWPotentialIntegral101.I101, KWReduced103.rawPotential103 n q r h)
        = (∫ h in KWPotentialIntegral101.I101, KWPotentialIntegral101.potential101 n q r h)
          - 2 * ∫ h in KWPotentialIntegral101.I101, KWPotentialIntegral101.mass101 q r h := by
  have hpot : MeasureTheory.IntegrableOn (potential101 n q r) I101 :=
    (KWPotentialClosed102.actual_potential_integral102 n q hq r hr hn hm).1
  have hmass : MeasureTheory.IntegrableOn (mass101 q r) I101 :=
    mass_integrable101 n q hq r hr hn hm
  have hmass2 : MeasureTheory.IntegrableOn (fun h : ℝ => 2 * mass101 q r h) I101 :=
    hmass.const_mul 2
  have hfun : KWReduced103.rawPotential103 n q r
      = fun h : ℝ => potential101 n q r h - 2 * mass101 q r h :=
    funext fun h => rawPotential_eq103 n q r h
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hpot.sub hmass2
  · simp only [rawPotential_eq103]
    rw [MeasureTheory.integral_sub hpot hmass2, MeasureTheory.integral_const_mul]

end KWRawPotential103

end

#check @KWRawPotential103.rawPotential_eq103
#check @KWRawPotential103.raw_potential_integral103
#print axioms KWRawPotential103.raw_potential_integral103
