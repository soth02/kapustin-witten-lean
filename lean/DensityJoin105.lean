/-
Packet 105 (frozen B5-L plan) -- the parent CONDITIONAL join.

This module contains the whole missing 105 implication, stated against the two
helper facts as explicit hypotheses:

  * `hlimit` : the generic compact-exhaustion integral limit (lane A);
  * `hcur`   : the actual boundary-current bracket limit (lane B).

Everything else is discharged here from ACCEPTED suppliers only:

  * `KWCompact104.actual_compact_density104` (B4-C) -- the compact identity with
    genuine integrability and boundary orientation `J b - J a`;
  * `KWCompact104.Vraw010_eq104`                    -- `Vraw010 = rawPotential103`;
  * `KWReducedFinal103.actual_reduced_integral103`  -- reduced/square integrability
    and the exact `reduced = square + potential101` integral identity;
  * `KWPotentialClosed102.actual_potential_integral102` -- `potential101` integrable;
  * `KWProfileFinal090.profile_integrable090`       -- `profileDensity090` integrable
    on the WHOLE open height interval.

`f010 n q r = profileDensity090 n q r` and `D010 q r = derivative103 q r` are
definitional (`CompactData010`, `D010_eq104`), so no coefficient, measure or
coordinate is changed anywhere below.  All integrals are Lebesgue `volume`
integrals; `I101 = Set.Ioo 0 1` literally.
-/
import CompactUnconditional104
import ReducedFinal103
import PotentialClosed102
import SharedExhaustion105

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology

noncomputable section

namespace KWEndpoint105

open KWInteger084 KWCompact010 KWCurrent009

/-- `I101` is literally `Set.Ioo 0 1`.  Definitional. -/
theorem I101_eq105 : KWPotentialIntegral101.I101 = Set.Ioo (0:ℝ) 1 := rfl

/-- **Pointwise alias.**  The frozen 103 reduced density IS the 010 summand pair
`D010 + Vraw010`: the derivative half is definitional, the RAW potential half is
the accepted 104 alias.  No `+2*mass` is introduced on either side. -/
theorem reduced_eq105 (n : ℤ) (q : Pair084) (r h : ℝ) :
    KWReduced103.reduced103 n q r h = D010 q r h + Vraw010 n q r h := by
  have hD : D010 q r h = KWReduced103.derivative103 q r h :=
    congrFun (KWCompact104.D010_eq104 q r) h
  rw [KWCompact104.Vraw010_eq104, hD]
  rfl

/-- **The compact identity, restated with `profileDensity090` and `reduced103`.**
This is exactly accepted 104 with the two aliases applied and the two summed
interval integrals merged; no new analysis. -/
theorem compact_step105 (n : ℤ) (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∫ h in a..b, KWProfileData090.profileDensity090 n q r h)
      = (∫ h in a..b, KWReduced103.reduced103 n q r h)
        + (current009 n q r b - current009 n q r a) := by
  obtain ⟨-, hD, hV, -, hid⟩ :=
    KWCompact104.actual_compact_density104 n q r a b hq hr hn hm ha hab hb
  have hsum : (∫ h in a..b, KWReduced103.reduced103 n q r h)
      = (∫ h in a..b, D010 q r h) + ∫ h in a..b, Vraw010 n q r h := by
    simp only [reduced_eq105]
    exact intervalIntegral.integral_add hD hV
  have halias : (∫ h in a..b, KWProfileData090.profileDensity090 n q r h)
      = ∫ h in a..b, f010 n q r h := rfl
  rw [halias, hid, hsum]
  ring

/-! ### The missing 105 implication -/

/-- **Full-interval transport, conditional on the two helper limits.**
Convergent compact integrals plus a vanishing current bracket give
`∫ profileDensity090 = ∫ reduced103` on the whole of `Set.Ioo 0 1`. -/
theorem profile_eq_reduced105_of (n : ℤ) (q : Pair084) (r : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r)
    (hlo : ∀ k, 0 < KWShared105.a105 k)
    (hab : ∀ k, KWShared105.a105 k < KWShared105.b105 k)
    (hhi : ∀ k, KWShared105.b105 k < 1)
    (hlimit : ∀ f : ℝ → ℝ, IntegrableOn f (Set.Ioo (0:ℝ) 1) volume →
      Tendsto (fun k => ∫ h in (KWShared105.a105 k)..(KWShared105.b105 k), f h)
        atTop (nhds (∫ h in Set.Ioo (0:ℝ) 1, f h)))
    (hcur : Tendsto (fun k => current009 n q r (KWShared105.b105 k)
              - current009 n q r (KWShared105.a105 k)) atTop (nhds (0:ℝ))) :
    (∫ h in Set.Ioo (0:ℝ) 1, KWProfileData090.profileDensity090 n q r h)
      = ∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.reduced103 n q r h := by
  have hfI : IntegrableOn (fun h => KWProfileData090.profileDensity090 n q r h)
      (Set.Ioo (0:ℝ) 1) volume :=
    KWProfileFinal090.profile_integrable090 q hq n r hr hm
  have hrI : IntegrableOn (KWReduced103.reduced103 n q r) (Set.Ioo (0:ℝ) 1) volume := by
    have h0 := (KWReducedFinal103.actual_reduced_integral103 n q hq r hr hn hm).2.2.1
    rwa [I101_eq105] at h0
  have hL := hlimit _ hfI
  have hR := (hlimit _ hrI).add hcur
  rw [add_zero] at hR
  refine tendsto_nhds_unique hL (hR.congr (fun k => ?_))
  exact (compact_step105 n q r _ _ hq hr hn hm (hlo k) (hab k) (hhi k)).symm

/-- **The frozen 105 primary event, conditional on the two helper limits.** -/
theorem actual_density_integral105_of (n : ℤ) (q : Pair084) (r : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r)
    (hlo : ∀ k, 0 < KWShared105.a105 k)
    (hab : ∀ k, KWShared105.a105 k < KWShared105.b105 k)
    (hhi : ∀ k, KWShared105.b105 k < 1)
    (hlimit : ∀ f : ℝ → ℝ, IntegrableOn f (Set.Ioo (0:ℝ) 1) volume →
      Tendsto (fun k => ∫ h in (KWShared105.a105 k)..(KWShared105.b105 k), f h)
        atTop (nhds (∫ h in Set.Ioo (0:ℝ) 1, f h)))
    (hcur : Tendsto (fun k => current009 n q r (KWShared105.b105 k)
              - current009 n q r (KWShared105.a105 k)) atTop (nhds (0:ℝ))) :
    IntegrableOn (fun h => KWProfileData090.profileDensity090 n q r h)
        (Set.Ioo (0:ℝ) 1) volume
      ∧ IntegrableOn (KWReduced103.square103 q r) (Set.Ioo (0:ℝ) 1) volume
      ∧ IntegrableOn (KWPotentialIntegral101.potential101 n q r) (Set.Ioo (0:ℝ) 1) volume
      ∧ (∫ h in Set.Ioo (0:ℝ) 1, KWProfileData090.profileDensity090 n q r h)
          = (∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.square103 q r h)
            + ∫ h in Set.Ioo (0:ℝ) 1, KWPotentialIntegral101.potential101 n q r h := by
  obtain ⟨-, -, -, hsq, hid, -⟩ :=
    KWReducedFinal103.actual_reduced_integral103 n q hq r hr hn hm
  have hpot := (KWPotentialClosed102.actual_potential_integral102 n q hq r hr hn hm).1
  rw [I101_eq105] at hsq hpot hid
  refine ⟨KWProfileFinal090.profile_integrable090 q hq n r hr hm, hsq, hpot, ?_⟩
  rw [profile_eq_reduced105_of n q r hq hr hn hm hlo hab hhi hlimit hcur, hid]

end KWEndpoint105

end

#check @KWEndpoint105.reduced_eq105
#check @KWEndpoint105.compact_step105
#check @KWEndpoint105.profile_eq_reduced105_of
#check @KWEndpoint105.actual_density_integral105_of
#print axioms KWEndpoint105.actual_density_integral105_of
