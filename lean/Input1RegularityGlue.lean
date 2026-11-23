import KerRealA1InteriorRegularityImport759
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
namespace Input1FourierReconstruction

/-- Smooth representatives on open subsets of the half-space agree wherever their
domains overlap. A countable subcover suffices for the almost-everywhere conclusion. -/
theorem glue {m : ℕ} (f : SpatialPoint → EuclideanSpace ℝ (Fin m))
    (h : ∀ x ∈ spatialH, ∃ U : Set SpatialPoint, IsOpen U ∧ x ∈ U ∧ U ⊆ spatialH ∧
      ∃ g : SpatialPoint → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ ∞ g U ∧
        f =ᵐ[volume.restrict U] g) :
    ∃ g : SpatialPoint → EuclideanSpace ℝ (Fin m),
      ContDiffOn ℝ ∞ g spatialH ∧ f =ᵐ[spatialMeasure] g := by
  classical
  choose U hopen hat hsub v hsmooth hae using fun i : spatialH => h i i.property
  let g := fun x => if hx : x ∈ spatialH then v ⟨x,hx⟩ x else 0
  have agree (i : spatialH) : EqOn g (v i) (U i) := by
    intro x hx
    have hH := hsub i hx
    let j : spatialH := ⟨x,hH⟩
    have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : U j ∩ U i ⊆ U j) (hae j)
    have h2 := ae_restrict_of_ae_restrict_of_subset (inter_subset_right : U j ∩ U i ⊆ U i) (hae i)
    have he := Measure.eqOn_open_of_ae_eq (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm h1) h2) ((hopen j).inter (hopen i))
      ((hsmooth j).continuousOn.mono inter_subset_left) ((hsmooth i).continuousOn.mono inter_subset_right)
    simpa only [g, dif_pos hH] using he (show x ∈ U j ∩ U i from ⟨hat j,hx⟩)
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    let i : spatialH := ⟨x,hx⟩
    have hn := (hopen i).mem_nhds (hat i)
    exact (((hsmooth i).contDiffAt hn).congr_of_eventuallyEq
      (Filter.mem_of_superset hn (fun y hy => agree i hy))).contDiffWithinAt
  · have cover : spatialH ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hat ⟨x,hx⟩⟩
    obtain ⟨S, count, hc⟩ := (HereditarilyLindelof_LindelofSets spatialH).elim_countable_subcover U hopen cover
    apply ae_restrict_of_ae_restrict_of_subset hc
    apply (ae_eq_restrict_biUnion_iff U count f g).2
    intro i _
    exact (hae i).trans ((ae_restrict_mem (hopen i).measurableSet).mono (fun x hx => (agree i hx).symm))

/-- It suffices to recover smooth representatives of the compact localizations.
Division by the smooth cutoff on its nonzero set recovers the original field. -/
theorem of_localizations {m : ℕ} (f : SpatialPoint → EuclideanSpace ℝ (Fin m))
    (h : ∀ χ : SpatialPoint → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ spatialH →
      ∃ v : SpatialPoint → EuclideanSpace ℝ (Fin m), ContDiff ℝ ∞ v ∧
        (fun x => χ x • f x) =ᵐ[volume.restrict spatialH] v) :
    ∃ g : SpatialPoint → EuclideanSpace ℝ (Fin m),
      ContDiffOn ℝ ∞ g spatialH ∧ f =ᵐ[spatialMeasure] g := by
  apply glue
  intro x hx
  have hH : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply (2 : Fin 3))
  obtain ⟨χ, hχsub, hχcpt, hχ, _, hxχ⟩ := exists_smooth_tsupport_subset (hH.mem_nhds hx)
  obtain ⟨v,hv,hae⟩ := h χ hχ hχcpt hχsub
  have hop : IsOpen (Function.support χ) := hχ.continuous.isOpen_support
  have hsub : Function.support χ ⊆ spatialH := (subset_tsupport χ).trans hχsub
  refine ⟨_, hop, (show χ x ≠ 0 by simp [hxχ]), hsub, fun z => (χ z)⁻¹ • v z,
    (hχ.contDiffOn.inv (fun z hz => hz)).smul hv.contDiffOn, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae, ae_restrict_mem hop.measurableSet] with z hz hs
  rw [← hz, inv_smul_smul₀ (show χ z ≠ 0 from hs)]

end Input1FourierReconstruction
