import A3StaticSlices
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.Restrict
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealCountablePatchAE1066
theorem countable_cover_ae_transfer
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g gs : SpatialPoint → ℝ) (U : Omega → Set SpatialPoint)
    (hopen : ∀ i, IsOpen (U i)) (hmem : ∀ i, (i : SpatialPoint) ∈ U i)
    (hsub : ∀ i, U i ⊆ Omega)
    (hae : ∀ i, ∀ᵐ z : SpatialPoint ∂volume, z ∈ U i → gs z = g z) :
    (∃ s : Set Omega, s.Countable ∧ Omega = ⋃ i ∈ s, U i) ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) := by
  have hLind : IsLindelof Omega := HereditarilyLindelof_LindelofSets Omega
  have hcov : Omega ⊆ ⋃ i : Omega, U i :=
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
  obtain ⟨s, hs_count, hs_sub⟩ := hLind.elim_countable_subcover U hopen hcov
  have hOmega_eq : Omega = ⋃ i ∈ s, U i :=
    Set.Subset.antisymm hs_sub (Set.iUnion₂_subset fun i _ => hsub i)
  have hae_res : ∀ i ∈ s, gs =ᵐ[volume.restrict (U i)] g :=
    fun i _ => (ae_restrict_iff' (hopen i).measurableSet).mpr (hae i)
  have hae_biUnion : gs =ᵐ[volume.restrict (⋃ i ∈ s, U i)] g :=
    (ae_eq_restrict_biUnion_iff U hs_count gs g).mpr hae_res
  have hae_Omega : gs =ᵐ[volume.restrict Omega] g := by
    rwa [← hOmega_eq] at hae_biUnion
  exact ⟨⟨s, hs_count, hOmega_eq⟩, (ae_restrict_iff' hOmega.measurableSet).mp hae_Omega⟩
end KerRealCountablePatchAE1066
