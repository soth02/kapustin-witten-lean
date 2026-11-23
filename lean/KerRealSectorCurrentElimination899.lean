import KerRealJoinObjects796

/-! Literal 796 current-to-sector implication, proved with every original guard. -/
set_option autoImplicit false
namespace KerRealSectorCurrentElimination899
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem sector_from_current796
    (hdiv : DivergenceCutoff) (hn : NonnegativeZero)
    (s : Fin 5) (f : Field) (J : SpatialPoint → CurrentValue)
    (hL : MemLp (proj s f) 2 spatialMeasure)
    (hJ : ContDiffOn ℝ (∞ : WithTop ℕ∞) J spatialH)
    (heq : ∀ z ∈ spatialH, divergence J z = density s f z)
    (hb : BottomFlux J) (ho : OuterFlux J)
    (hbi : ∀ L : ℝ, 0 < L → ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      IntegrableOn (fun z => |J z 2|) (bottomStrip ε L) spatialMeasure)
    (hoi : ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      IntegrableOn (fun z => ‖J z‖) (outerShell L) spatialMeasure) :
    proj s f =ᵐ[spatialMeasure] 0 := by
  have hWi : Integrable (density s f) spatialMeasure :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  have hW0 : (∫ z, density s f z ∂spatialMeasure) = 0 :=
    hdiv J (density s f) hJ hWi heq hb ho hbi hoi
  have hzero := hn (density s f) hWi (Filter.Eventually.of_forall (fun z => sq_nonneg ‖proj s f z‖)) hW0
  filter_upwards [hzero] with z hz
  have hsq : ‖proj s f z‖ ^ 2 = 0 := hz
  simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using hsq
end KerRealSectorCurrentElimination899
