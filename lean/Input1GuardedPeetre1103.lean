import Stmt1101

/-! Job input1-guardedjoin-1103-2e6862: accepted 1101 unit U1 in Lean.
The guards `hd, hs` are introduced before the radius, `HRK` and the core (T) block are selected from
`HSel1101`; accepted 217 `h088_of_hRK_hT` is applied at those arguments, and the guarded result is fed to
accepted 171 `hcoercive_of_deep` inside the same `hd, hs` lambda, then to `three_inputs` at the SAME `d`.
No estimate, `HRK`, `CoreT` supplier or joint datum is proved here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Input1GuardedPeetre1103
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports KWA1Operator
open KWA3SliceCore KWE3JetCarrier121 KWE3HExt146 KWCoreLowerBoundTyped161
open KWE3RestrictK147Rev KWEnergyRestrict170 KWEnergyCutoff178 Peetre177 KWEnergyPeetreE3Lean217
open KWRealContract1101Probe

/-- U1: the guarded selection gives the guarded h088 (217 applied after `intro hd hs`). -/
theorem h088_guarded_of_hsel (d : Data) (hsel : HSel1101 d) : H088G1101 d := by
  intro hd hs
  obtain ⟨ρ, hρ, hRK, hT⟩ := hsel hd hs
  exact h088_of_hRK_hT d ρ hρ hRK hT

/-- The consuming application: 171 `hcoercive_of_deep` under the guards, then `three_inputs`. -/
theorem minimum_kw_target_of_deep_guarded (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, KWA2CoreSobolev.Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (hsel : HSel1101 d)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWMinimumTargetThreeInputs.conditional_minimum_kw_target_three_inputs d
    (fun hd hs => KWCoreLowerBoundBridges171.hcoercive_of_deep d hBound hSYM hROOT
      (h088_guarded_of_hsel d hsel hd hs) hd hs)
    hannihilator hORD

end Input1GuardedPeetre1103
