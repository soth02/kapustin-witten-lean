import KerRealLocalPairingAE1054
import Mathlib.MeasureTheory.Measure.OpenPos
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealSmoothPatchOverlap1063
theorem smooth_patch_overlap
    (U1 U2 : Set SpatialPoint) (hU1 : IsOpen U1) (hU2 : IsOpen U2)
    (g h1 h2 : SpatialPoint → ℝ)
    (hg1 : LocallyIntegrableOn g U1 volume) (hg2 : LocallyIntegrableOn g U2 volume)
    (hh1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) h1 U1)
    (hh2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) h2 U2)
    (hp1 : ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
      HasCompactSupport phi → tsupport phi ⊆ U1 →
      (∫ z : SpatialPoint, h1 z * phi z) = ∫ z : SpatialPoint, g z * phi z)
    (hp2 : ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
      HasCompactSupport phi → tsupport phi ⊆ U2 →
      (∫ z : SpatialPoint, h2 z * phi z) = ∫ z : SpatialPoint, g z * phi z) :
    Set.EqOn h1 h2 (U1 ∩ U2) := by
  have hae1 : ∀ᵐ z : SpatialPoint ∂volume, z ∈ U1 → h1 z = g z :=
    KerRealLocalPairingAE1054.local_ae_of_compact_test_pairings U1 hU1 g h1 hg1 hh1 hp1
  have hae2 : ∀ᵐ z : SpatialPoint ∂volume, z ∈ U2 → h2 z = g z :=
    KerRealLocalPairingAE1054.local_ae_of_compact_test_pairings U2 hU2 g h2 hg2 hh2 hp2
  have hae_imp : ∀ᵐ z : SpatialPoint ∂volume, z ∈ U1 ∩ U2 → h1 z = h2 z := by
    filter_upwards [hae1, hae2] with z hz1 hz2 hz
    exact (hz1 hz.1).trans (hz2 hz.2).symm
  have hae12 : h1 =ᵐ[volume.restrict (U1 ∩ U2)] h2 :=
    (ae_restrict_iff' (hU1.inter hU2).measurableSet).mpr hae_imp
  exact Measure.eqOn_open_of_ae_eq hae12 (hU1.inter hU2)
    (hh1.continuousOn.mono Set.inter_subset_left)
    (hh2.continuousOn.mono Set.inter_subset_right)
end KerRealSmoothPatchOverlap1063
