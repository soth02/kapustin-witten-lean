import Peetre217
import Bridges171
import Main178

/-! Job input1-realcontract-1101-591f7c: STATEMENT PROBE ONLY (zero theorems, zero proofs).
Elaborates the typed premise and conclusion Props of contract unit U1 so every identifier and binder
resolves in the accepted 217/171/187 environment.  Defines Props; proves nothing. -/

set_option autoImplicit false
noncomputable section
namespace KWRealContract1101Probe
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports KWA1Operator
open KWA3SliceCore KWE3JetCarrier121 KWE3HExt146 KWCoreLowerBoundTyped161
open KWE3RestrictK147Rev KWEnergyRestrict170 KWEnergyCutoff178 Peetre177 KWEnergyPeetreE3Lean217

/-- U1 premise: under the guards, one radius `ρ` with `HRK ρ` and the core (T) for every `(C, hB)`. -/
def HSel1101 (d : Data) : Prop :=
  ∀ _hd : ValidData d, ScalarData d →
    ∃ ρ : ℝ, ∃ hρ : 0 ≤ ρ, HRK ρ ∧
      ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), ∃ K : ℝ, CoreT d C hB ρ hρ K

/-- U1 conclusion: the guarded h088 (hd, hs introduced before the unguarded `∀ C hB` body). -/
def H088G1101 (d : Data) : Prop :=
  ∀ _hd : ValidData d, ScalarData d →
    ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖

/-- The literal unguarded h088 slot of Bridges171 `minimum_kw_target_of_deep` (copied, for comparison). -/
def H088Unguarded (d : Data) : Prop :=
  ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖

end KWRealContract1101Probe

set_option pp.fullNames true
#print KWRealContract1101Probe.HSel1101
#print KWRealContract1101Probe.H088G1101
#check @KWEnergyPeetreE3Lean217.h088_of_hRK_hT
#check @KWCoreLowerBoundBridges171.hcoercive_of_deep
