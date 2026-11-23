import Input1GuardedEndpointHsymHrk1181
import HBound189

/-! Job input1-hboundjoin-1184-526905 (card Input1GuardedHBoundJoin1184).
The bound premise `hBound` of the accepted Input 1 endpoints is discharged by accepted 189
`KWCoreHBound189.hBound_actual d` (no hypothesis):
* H1: the guarded `hcoercive` slot (1103 route, corrected text of review input1-binderledger-1181 scope (2));
* H2: accepted 1103 `minimum_kw_target_of_deep_guarded` with `hBound` supplied;
* H3: accepted 1181 A2 `minimum_kw_target_of_guarded_coreT1181` with `hBound` supplied.
After H3 the Input 1 endpoint keeps exactly `hROOT`, `hcore`, `hannihilator`, `hORD`.
No hROOT, CoreT/hcore, hannihilator, hORD or joint-datum supplier is proved here; no new definition. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Input1GuardedHBound1184
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports KWA1Operator
open KWA3SliceCore KWE3JetCarrier121 KWE3HExt146 KWCoreLowerBoundTyped161
open KWE3RestrictK147Rev KWEnergyRestrict170 KWEnergyCutoff178 Peetre177 KWEnergyPeetreE3Lean217
open KWRealContract1101Probe

/-- H1: the guarded coercive slot of `three_inputs`, with `hBound := hBound_actual d`. -/
theorem hcoercive_guarded_hb1184 (d : Data)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, KWA2CoreSobolev.Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (hsel : KWRealContract1101Probe.HSel1101 d) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∃ C0 : ℝ, 0 < C0 ∧
      KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  fun hd hs => KWCoreLowerBoundBridges171.hcoercive_of_deep d (KWCoreHBound189.hBound_actual d) hSYM hROOT
    (Input1GuardedPeetre1103.h088_guarded_of_hsel d hsel hd hs) hd hs

/-- H2: accepted 1103 `minimum_kw_target_of_deep_guarded` with `hBound` discharged. -/
theorem minimum_kw_target_of_deep_guarded_hb1184 (d : Data)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, KWA2CoreSobolev.Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (hsel : HSel1101 d)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  Input1GuardedPeetre1103.minimum_kw_target_of_deep_guarded d (KWCoreHBound189.hBound_actual d)
    hSYM hROOT hsel hannihilator hORD

/-- H3 (U-HB-A): accepted 1181 A2 endpoint with `hBound` discharged. -/
theorem minimum_kw_target_of_guarded_coreT_hb1184 (d : Data)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (hcore : ∀ _hd : ValidData d, ScalarData d →
      ∃ ρ : ℝ, ∃ hρ : 0 ≤ ρ, ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), ∃ K : ℝ, CoreT d C hB ρ hρ K)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  Input1GuardedEndpointHsymHrk1181.minimum_kw_target_of_guarded_coreT1181 d (KWCoreHBound189.hBound_actual d)
    hROOT hcore hannihilator hORD

end Input1GuardedHBound1184

#print axioms Input1GuardedHBound1184.hcoercive_guarded_hb1184
#print axioms Input1GuardedHBound1184.minimum_kw_target_of_deep_guarded_hb1184
#print axioms Input1GuardedHBound1184.minimum_kw_target_of_guarded_coreT_hb1184
