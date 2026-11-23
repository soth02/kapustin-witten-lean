import KerRealPoissonTestProducts1050
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
set_option autoImplicit false
noncomputable section
namespace KerRealLocalPairingAE1054
open KWA3StaticSlices MeasureTheory Set
open scoped ContDiff
theorem local_ae_of_compact_test_pairings (W : Set SpatialPoint) (hW : IsOpen W)
    (g h : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g W volume)
    (hh : ContDiffOn ℝ (∞ : WithTop ℕ∞) h W)
    (hpair : ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi → tsupport phi ⊆ W →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) :
    ∀ᵐ z : SpatialPoint, z ∈ W → h z = g z := by
  have hh_loc : LocallyIntegrableOn h W volume :=
    hh.continuousOn.locallyIntegrableOn hW.measurableSet
  have hsub_loc : LocallyIntegrableOn (h - g) W volume :=
    hh_loc.sub hg
  have hae : ∀ᵐ z : SpatialPoint ∂volume, z ∈ W → (h - g) z = 0 := by
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub_loc ?_
    intro phi hphi hphi_c hphiW
    have hint_h : Integrable (fun z : SpatialPoint => h z * phi z) volume :=
      KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050 W hW h phi hh_loc
        hphi.continuous hphi_c hphiW
    have hint_g : Integrable (fun z : SpatialPoint => g z * phi z) volume :=
      KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050 W hW g phi hg
        hphi.continuous hphi_c hphiW
    have hfun : (fun z : SpatialPoint => phi z • (h - g) z) =
        (fun z : SpatialPoint => h z * phi z - g z * phi z) := by
      ext z
      simp only [Pi.sub_apply, smul_eq_mul]
      ring
    rw [hfun, integral_sub hint_h hint_g, sub_eq_zero]
    exact hpair phi hphi hphi_c hphiW
  filter_upwards [hae] with z hz hzW
  exact sub_eq_zero.mp (hz hzW)
end KerRealLocalPairingAE1054
