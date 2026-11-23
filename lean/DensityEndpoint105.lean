/-
Packet 105 (frozen B5-L plan) -- **THE PRIMARY EVENT, UNCONDITIONAL.**

`DensityJoin105` carries the whole missing 105 implication conditionally on the
two helper limits.  This module discharges BOTH of them from the two compiled
lane outputs and states the frozen target with NO integrability, convergence,
current-limit, coefficient, positivity or analytic-class premise:

    only  PairCore084 q,  0 < r,  (2 : ℤ) ≤ n,  Mode084 n q r.

The exhaustion is the frozen shared one, `a105 k = 1/(k+3)`, `b105 k = 1 - a105 k`
(`SharedExhaustion105`, frozen before helper dispatch).  Lane A supplies the
generic compact-window integral limit for ANY function integrable on
`Set.Ioo 0 1`; lane B supplies the strict interval bounds, both plain limits and
the actual boundary-current bracket limit built from the accepted B5-E one-sided
endpoint theorems on their correct filters.

Every integral below is a Lebesgue `volume` integral over `Set.Ioo (0:ℝ) 1`.
-/
import DensityJoin105
import CompactIntegralLimit105
import ExhaustionEndpoints105

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology

noncomputable section

namespace KWEndpoint105

open KWInteger084 KWCurrent009

/-- The lane-A limit, specialized to the frozen shared exhaustion.  Still generic
in `f`: no property of the KW fields is used. -/
theorem shared_limit105 (f : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioo (0:ℝ) 1) volume) :
    Tendsto (fun k => ∫ h in (KWShared105.a105 k)..(KWShared105.b105 k), f h)
      atTop (nhds (∫ h in Set.Ioo (0:ℝ) 1, f h)) :=
  KWLimitA105.compact_integral_limit105 hf
    KWExhaustB105.a105_pos105 KWExhaustB105.a105_lt_b105 KWExhaustB105.b105_lt_one105
    KWExhaustB105.a105_tendsto_nhds105 KWExhaustB105.b105_tendsto_nhds105

/-- **P105, the frozen primary event.**  On the ORIGINAL core/mode domain --
an admissible core pair, a positive radius, an integer mode `n ≥ 2` and the
integer all-angle mode law, and nothing else -- the actual profile density, the
Picone shifted square and the actual angular potential are each integrable on
the whole open height interval `Set.Ioo 0 1`, and

    ∫ profileDensity090  =  ∫ square103  +  ∫ potential101 .

`square103` keeps the `p096 = 1 - h^2` weight and both unweighted `Fin 24`
shifted derivative-square sums; `potential101` keeps its `+2*mass` contribution.
No coordinate, measure or coefficient is changed. -/
theorem actual_density_integral105 (n : ℤ) (q : Pair084) (r : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    IntegrableOn (fun h => KWProfileData090.profileDensity090 n q r h)
        (Set.Ioo (0:ℝ) 1) volume
      ∧ IntegrableOn (KWReduced103.square103 q r) (Set.Ioo (0:ℝ) 1) volume
      ∧ IntegrableOn (KWPotentialIntegral101.potential101 n q r) (Set.Ioo (0:ℝ) 1) volume
      ∧ (∫ h in Set.Ioo (0:ℝ) 1, KWProfileData090.profileDensity090 n q r h)
          = (∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.square103 q r h)
            + ∫ h in Set.Ioo (0:ℝ) 1, KWPotentialIntegral101.potential101 n q r h :=
  actual_density_integral105_of n q r hq hr hn hm
    KWExhaustB105.a105_pos105 KWExhaustB105.a105_lt_b105 KWExhaustB105.b105_lt_one105
    shared_limit105
    (KWExhaustB105.current_bracket_tendsto105 n q hq r hr hn hm)

/-- **Intermediate export.**  The full-interval equality with the reduced density,
also unconditional.  This is the statement B5-S consumes together with the
accepted 103 square/potential identity. -/
theorem actual_profile_eq_reduced105 (n : ℤ) (q : Pair084) (r : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    (∫ h in Set.Ioo (0:ℝ) 1, KWProfileData090.profileDensity090 n q r h)
      = ∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.reduced103 n q r h :=
  profile_eq_reduced105_of n q r hq hr hn hm
    KWExhaustB105.a105_pos105 KWExhaustB105.a105_lt_b105 KWExhaustB105.b105_lt_one105
    shared_limit105
    (KWExhaustB105.current_bracket_tendsto105 n q hq r hr hn hm)

end KWEndpoint105

end

#check @KWEndpoint105.shared_limit105
#check @KWEndpoint105.actual_profile_eq_reduced105
#check @KWEndpoint105.actual_density_integral105
#print axioms KWEndpoint105.actual_profile_eq_reduced105
#print axioms KWEndpoint105.actual_density_integral105
