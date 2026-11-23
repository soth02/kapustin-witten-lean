import Input1GuardedPeetre1103
import Cover341
import Sym218

/-! Job input1-hsymhrk-1181-63b141 (card Input1GuardedEndpointHsymHrk1181).
Re-export of accepted 1103 with two accepted premises plugged in:
* A1: the guarded CoreT selection gives the unchanged `HSel1101 d`; the `HRK ρ` conjunct is supplied by
  accepted 345 `HRKTriangle341.hrk_universal` at the SAME `ρ, hρ` selected under the SAME guards `hd, hs`.
* A2: `MinimumKWTarget d` from `hBound`, `hROOT`, the guarded CoreT selection, `hannihilator`, `hORD`;
  `hSYM` is accepted 218 `KWCoreSymHC3Lean218.hSYM_actual d`, `hsel` is A1.
No CoreT, hBound, hROOT, hannihilator, hORD or joint-datum supplier is proved here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Input1GuardedEndpointHsymHrk1181
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports KWA1Operator
open KWA3SliceCore KWE3JetCarrier121 KWE3HExt146 KWCoreLowerBoundTyped161
open KWE3RestrictK147Rev KWEnergyRestrict170 KWEnergyCutoff178 Peetre177 KWEnergyPeetreE3Lean217
open KWRealContract1101Probe

/-- A1: the guarded CoreT selection, with `HRK ρ` supplied by accepted `hrk_universal` at the selected `ρ`. -/
theorem hsel_of_guarded_coreT1181 (d : Data)
    (hcore : ∀ _hd : ValidData d, ScalarData d →
      ∃ ρ : ℝ, ∃ hρ : 0 ≤ ρ, ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), ∃ K : ℝ, CoreT d C hB ρ hρ K) :
    HSel1101 d := by
  intro hd hs
  obtain ⟨ρ, hρ, hT⟩ := hcore hd hs
  exact ⟨ρ, hρ, HRKTriangle341.hrk_universal ρ hρ, hT⟩

/-- A2: the guarded Input 1 endpoint with `hSYM` and the `HRK` conjunct discharged. -/
theorem minimum_kw_target_of_guarded_coreT1181 (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (hcore : ∀ _hd : ValidData d, ScalarData d →
      ∃ ρ : ℝ, ∃ hρ : 0 ≤ ρ, ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), ∃ K : ℝ, CoreT d C hB ρ hρ K)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  Input1GuardedPeetre1103.minimum_kw_target_of_deep_guarded d hBound (KWCoreSymHC3Lean218.hSYM_actual d) hROOT
    (hsel_of_guarded_coreT1181 d hcore) hannihilator hORD

end Input1GuardedEndpointHsymHrk1181

#print axioms Input1GuardedEndpointHsymHrk1181.hsel_of_guarded_coreT1181
#print axioms Input1GuardedEndpointHsymHrk1181.minimum_kw_target_of_guarded_coreT1181
