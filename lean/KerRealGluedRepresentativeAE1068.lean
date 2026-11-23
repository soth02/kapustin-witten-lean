import KerRealSmoothRepresentativeGlue1066
import KerRealCountablePatchAE1066
import KerRealLocalPairingAE1054
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealGluedRepresentativeAE1068
theorem glued_representative_ae
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hloc : ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) := by
  classical
  have hP06 : ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
        IsOpen U → U ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h U →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U →
          (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        Set.EqOn gs h U) :=
    KerRealSmoothRepresentativeGlue1066.smooth_representative_glue Omega hOmega g hg hloc
  rcases hP06 with ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn⟩
  have hpatch_ae : ∀ (W : Set SpatialPoint) (h : SpatialPoint → ℝ),
      IsOpen W → W ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h W →
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ W →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ W → gs z = g z) := by
    intro W h hW_open hW_sub hh hpair
    have hloc_ae : ∀ᵐ z : SpatialPoint ∂volume, z ∈ W → h z = g z :=
      KerRealLocalPairingAE1054.local_ae_of_compact_test_pairings
        W hW_open g h (hg.mono_set hW_sub) hh hpair
    have heq_W : Set.EqOn gs h W := hgs_eqOn W h hW_open hW_sub hh hpair
    filter_upwards [hloc_ae] with z hz hzW
    exact (heq_W hzW).trans (hz hzW)
  have hloc_sub : ∀ i : Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      (i : SpatialPoint) ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) :=
    fun i => hloc (i : SpatialPoint) i.2
  choose U h hxU hU_open hU_sub hh hpair using hloc_sub
  have hP07 : (∃ s : Set Omega, s.Countable ∧ Omega = ⋃ i ∈ s, U i) ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) :=
    KerRealCountablePatchAE1066.countable_cover_ae_transfer
      Omega hOmega g gs U hU_open hxU hU_sub
      (fun i => hpatch_ae (U i) (h i) (hU_open i) (hU_sub i) (hh i) (hpair i))
  exact ⟨gs, hgs_ext, hgs_smooth, hP07.2⟩
end KerRealGluedRepresentativeAE1068
