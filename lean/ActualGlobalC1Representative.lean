import ActualLocalC1Representative
import ActualGlobalContinuousRepresentative

noncomputable section
set_option autoImplicit false
namespace KWActualLocalC1Representative
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry
open KWActualContinuousRepresentative MeasureTheory Set Filter
open scoped ContDiff Topology

/-- Upgrade the already identified global continuous representative locally.
No new exceptional-set union or replacement weak entry is introduced. -/
theorem actual_global_C1_representative
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) :
    ∃ v : Correction, ContDiffOn ℝ 1 (correctionValue v) halfSpace ∧
      correctionValue (physicalField d s nu X) =ᵐ[halfSpaceMeasure] correctionValue v := by
  obtain ⟨v,hvc,hve⟩ := actual_global_continuous_representative d s hg nu hnu X he
  refine ⟨v,?_,hve⟩
  intro p hp
  obtain ⟨W,hWo,hWp,hWH,w,hw,hwe⟩ :=
    actual_local_C1_representative d s hg nu hnu X he p hp
  have hae : correctionValue (physicalField d s nu X) =ᵐ[volume.restrict W]
      correctionValue v := ae_restrict_of_ae_restrict_of_subset hWH hve
  have heq : EqOn (correctionValue v) (correctionValue w) W :=
    Measure.eqOn_open_of_ae_eq (hae.symm.trans hwe) hWo (hvc.mono hWH)
      hw.continuous.continuousOn
  have hev : correctionValue v =ᶠ[𝓝 p] correctionValue w :=
    Filter.eventuallyEq_of_mem (hWo.mem_nhds hWp) heq
  exact (hw.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

end KWActualLocalC1Representative
