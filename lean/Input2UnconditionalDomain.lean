import Input2OriginalAngularGap
import Input2KnotPhysicalCriterion
import Input2ActualAngularHardy

set_option autoImplicit false
namespace Input2Unconditional
open KWTargetApproximation KWMinimumTarget Input2KnotRecovery

/-- The original spatial operator has equal minimal and maximal domains on every valid scalar datum. -/
theorem domain (d : Data) : Input2ActualDomain.DomainPackage d := by
  apply domain_at_data d
  intro hd hs
  obtain ⟨C,B,hC,hB⟩ := original_graph_exists
  obtain ⟨L,hL,hHardy⟩ := Input2AngularGraph.original_core_hardy d hd hs C B hC hB
  exact ⟨C,B,hC,hB,Input2BandTransfer.original_core_gap C B hC hB,L,hL,hHardy⟩

theorem static_zero_annihilator (d : Data) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  Input2DomainZeroAnnihilator055.hannihilator_of_dom d (domain d)

end Input2Unconditional
