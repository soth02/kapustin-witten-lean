import Input2AdjointSymmetryZeroAnnihilator055
import AdjointEq354
import Bridges171

set_option autoImplicit false
open scoped LinearPMap
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3EnergyCarrier KWA2CoreSobolev KWA3CoreCoerciveUniqueness
open KWA3StaticTimeSplit KWA3OutputL2 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWA3SliceEnergy KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetEnergy
open KWA3NormIntegrals KWA3CoreIBP KWCoreLowerBoundTyped161
open KWA1Operator

namespace Input2DomainZeroAnnihilator055

theorem hannihilator_of_dom (d : KWTargetApproximation.Data)
    (hDOM : ∀ _hd : KWTargetApproximation.ValidData d,
      ∃ H : (KWSzaHtail258.Carrier KWSeamm280.muX) →ₗ.[ℂ] (KWSzaHtail258.Carrier KWSeamm280.muX),
        IsSelfAdjoint H ∧
        (∀ hs : KWMinimumTarget.ScalarData d, KWHx644.T_d d hs.1 ≤ H) ∧
        (∀ hs : KWMinimumTarget.ScalarData d,
          H.domain = (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)) :
    ∀ _hd : KWTargetApproximation.ValidData d,
      ∀ hs : KWMinimumTarget.ScalarData d,
        KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1  := by
  intro hd hsFull
  obtain ⟨H, hSA, hTH, hdom⟩ := hDOM hd
  have hsym := (KWWZAdjEq354.adjoint_eq_of_binders
    (KWHx644.T_d_dense d hsFull.1) (hTH hsFull) hSA (hdom hsFull)).2
  exact Input2AdjointSymmetryZeroAnnihilator055.sza_of_adjoint_symm d hsFull.1 hsym

theorem minimum_kw_target_of_dom (d : KWTargetApproximation.Data)
    (hDOM : ∀ _hd : KWTargetApproximation.ValidData d,
      ∃ H : (KWSzaHtail258.Carrier KWSeamm280.muX) →ₗ.[ℂ] (KWSzaHtail258.Carrier KWSeamm280.muX),
        IsSelfAdjoint H ∧
        (∀ hs : KWMinimumTarget.ScalarData d, KWHx644.T_d d hs.1 ≤ H) ∧
        (∀ hs : KWMinimumTarget.ScalarData d,
          H.domain = (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain))
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hSYM : ∀ _hd : ValidData d, ScalarData d →
      ∀ u : Correction, Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d →
      ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥ →
        ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) :
    MinimumKWTarget d  := by
  exact KWCoreLowerBoundBridges171.minimum_kw_target_of_deep d
    hBound hSYM hROOT h088 (hannihilator_of_dom d hDOM) hORD

end Input2DomainZeroAnnihilator055
