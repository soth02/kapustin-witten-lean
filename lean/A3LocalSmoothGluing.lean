import A3SmoothWeakIdentification
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
namespace KWA3LocalSmoothGluing
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3SmoothCoreTools
open KWA2QuadraticAlgebra MeasureTheory Set Filter
open scoped ContDiff Topology

/-- Every interior point has a smooth representative on an open neighborhood,
equal almost everywhere to the SAME actual field. No gauge transformation,
equation, derivative identification, or global smoothness is assumed. -/
def LocalSmoothRepresentatives (w : Correction) : Prop :=
  ∀ p ∈ halfSpace, ∃ U : Set Point,
    IsOpen U ∧ p ∈ U ∧ U ⊆ halfSpace ∧ ∃ v : Correction,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue v) U ∧
      correctionValue v =ᵐ[volume.restrict U] correctionValue w

/-- Continuity upgrades common almost-everywhere values to literal agreement
on the open overlap, using positivity of the actual ambient volume. -/
theorem overlap_agreement (w v z : Correction) (U V : Set Point)
    (hU : IsOpen U) (hV : IsOpen V)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue v) U)
    (hz : ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue z) V)
    (hev : correctionValue v =ᵐ[volume.restrict U] correctionValue w)
    (hez : correctionValue z =ᵐ[volume.restrict V] correctionValue w) :
    EqOn (correctionValue v) (correctionValue z) (U ∩ V) := by
  have hev' : correctionValue v =ᵐ[volume.restrict (U ∩ V)] correctionValue w :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hev
  have hez' : correctionValue z =ᵐ[volume.restrict (U ∩ V)] correctionValue w :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hez
  exact Measure.eqOn_open_of_ae_eq (μ := volume)
    (hev'.trans hez'.symm)
    (hU.inter hV)
    (hv.continuousOn.mono inter_subset_left)
    (hz.continuousOn.mono inter_subset_right)

/-- Local smooth representatives glue to one actual correction on H. The
countable subcover is used only for combining exceptional null sets. -/
theorem exists_smooth_representative (w : Correction) (hw : LocalSmoothRepresentatives w) :
    ∃ v : Correction, SmoothCorrection v ∧
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue w := by
  classical
  choose U hU hm hUH v hv he using (fun p : halfSpace => hw p p.property)
  let W : Point → State := fun p =>
    if hp : p ∈ halfSpace then correctionValue (v ⟨p,hp⟩) p else 0
  have hWU (x : halfSpace) : EqOn W (correctionValue (v x)) (U x) := by
    intro p hp
    have hpH : p ∈ halfSpace := hUH x hp
    dsimp [W]
    rw [dif_pos hpH]
    exact overlap_agreement w (v ⟨p,hpH⟩) (v x) (U ⟨p,hpH⟩) (U x)
      (hU _) (hU _) (hv _) (hv _) (he _) (he _) ⟨hm ⟨p,hpH⟩,hp⟩
  have hWs : ContDiffOn ℝ (∞ : WithTop ℕ∞) W halfSpace := by
    intro p hp
    let x : halfSpace := ⟨p,hp⟩
    have hlocal : W =ᶠ[𝓝 p] correctionValue (v x) :=
      Filter.eventuallyEq_of_mem (hU x |>.mem_nhds (hm x)) (hWU x)
    exact (((hv x) p (hm x)).contDiffAt ((hU x).mem_nhds (hm x))).congr_of_eventuallyEq
      hlocal |>.contDiffWithinAt
  have hcover : halfSpace ⊆ ⋃ x : halfSpace, U x := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hm ⟨p,hp⟩⟩
  obtain ⟨c,hc,hcCover⟩ := (IsLindelof.of_coe : IsLindelof halfSpace).elim_countable_subcover U hU hcover
  have hall : ∀ᵐ p ∂volume, ∀ x ∈ c, p ∈ U x → W p = correctionValue w p := by
    apply (ae_ball_iff hc).mpr
    intro x hx
    apply (ae_restrict_iff' (hU x).measurableSet).mp
    filter_upwards [he x,ae_restrict_mem (hU x).measurableSet] with p hp hpU
    exact (hWU x hpU).trans hp
  have hWe : W =ᵐ[halfSpaceMeasure] correctionValue w := by
    filter_upwards [ae_restrict_of_ae hall,ae_restrict_mem halfSpace_open.measurableSet] with p hp hpH
    obtain ⟨x,hpx⟩ := mem_iUnion.mp (hcCover hpH)
    obtain ⟨hxc,hpx⟩ := mem_iUnion.mp hpx
    exact hp x hxc hpx
  let glued : Correction := ((fun p => (W p).1),(fun p => (W p).2))
  refine ⟨glued,?_,?_⟩
  · exact hWs
  · exact hWe

end KWA3LocalSmoothGluing
