import CPhysOriginalMixedDensityProductIntegrability183
import CPhysOriginalSpecifiedCartesianDerivatives183
import CPhysOriginalShiftedPairingTimeFTC178
import CPhysSignedBilinearGreenFullHeight173
import CPhysOriginalRadialDerivativeDomain167
import CPhysOriginalFourierDomain069
import MFCPairing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open scoped BigOperators
open KWCPhys363 MeasureTheory
namespace CPhysOriginalMixedDensityCancellation185

theorem original_mixed_densities_product_integrals_zero
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    let g : ℝ → P := fun t => prof v n t;
    let d : ℝ → P := fun t (H : Height) => radialDeriv v n t (H : ℝ);
    let w : ℝ → ℝ → C24 := fun t h => extend (g t) h;
    let dw : ℝ → ℝ → C24 := fun t h => radialDeriv v n t h;
    let z : ℝ → ℝ → C24 := fun t h => Tn n (g t) h - (1 / 2 : ℂ) • w t h;
    let dz : ℝ → ℝ → C24 := fun t h => Tn n (d t) h - (1 / 2 : ℂ) • dw t h;
    let A : ℝ → ℝ → ℝ := fun t h => (∑ i : Fin 24, star (dw t h i) * z t h i).re;
    let B : ℝ → ℝ → ℝ := fun t h => (∑ i : Fin 24, star (w t h i) * dz t h i).re;
    let μ : MeasureTheory.Measure (ℝ × ℝ) :=
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1));
    (∫ th : ℝ × ℝ, A th.1 th.2 ∂μ) = 0 ∧
      (∫ th : ℝ × ℝ, B th.1 th.2 ∂μ) = 0 := by
  intro g d w dw z dz A B μ
  have hi := CPhysOriginalMixedDensityProductIntegrability183.original_mixed_densities_product_integrable v hv n
  change Integrable (fun th : ℝ × ℝ => A th.1 th.2) μ ∧
    Integrable (fun th : ℝ × ℝ => B th.1 th.2) μ at hi
  obtain ⟨hA, hB⟩ := hi
  have hheight (t : ℝ) :
      (∫ h : ℝ, (B t h - A t h) ∂volume.restrict (Set.Ioo (0 : ℝ) 1)) = 0 := by
    have hg := CPhysOriginalFourierDomain069.original_fourier_profile_mem_Dn v hv n t
    have hd := CPhysOriginalRadialDerivativeDomain167.original_radialDeriv_mem_Dn v hv n t
    have hgreen := CPhysSignedBilinearGreenFullHeight173.literal_signed_bilinear_green_full_height n (g t) (d t) hg hd
    dsimp only at hgreen
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at hgreen
    calc
      _ = ∫ h : ℝ in Set.Ioo (0 : ℝ) 1,
          ((∑ i : Fin 24, star (extend (g t) h i) * Tn n (d t) h i) -
            (∑ i : Fin 24, star (Tn n (g t) h i) * extend (d t) h i)).re := by
        apply integral_congr_ae
        filter_upwards [] with h
        rw [show extend (d t) h = dw t h from
          CPhysOriginalSpecifiedCartesianDerivatives183.extend_original_radialDeriv v n t h]
        exact (MFCPairing.shifted_green (w t h) (dw t h)
          (Tn n (g t) h) (Tn n (d t) h)).symm
      _ = 0 := hgreen
  have htime (h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
      (∫ t : ℝ, A t h + B t h) = 0 := by
    have ht := CPhysOriginalShiftedPairingTimeFTC178.original_shifted_pairing_time_FTC v hv n h hh.1 hh.2
    dsimp only at ht
    calc
      _ = ∫ t : ℝ, (∑ i : Fin 24,
          (star (dw t h i) * z t h i + star (w t h i) * dz t h i)).re := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact (MFCPairing.pairing_sum
          (fun i => star (dw t h i) * z t h i)
          (fun i => star (w t h i) * dz t h i)).symm
      _ = 0 := ht.2.2
  have hdiff : (∫ th : ℝ × ℝ, B th.1 th.2 - A th.1 th.2 ∂μ) = 0 := by
    have hsub : Integrable (fun th : ℝ × ℝ => B th.1 th.2 - A th.1 th.2)
        ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := hB.sub hA
    change (∫ th : ℝ × ℝ, B th.1 th.2 - A th.1 th.2
      ∂(volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) = 0
    rw [integral_prod _ hsub]
    simp only [hheight, integral_zero]
  have hsum : (∫ th : ℝ × ℝ, A th.1 th.2 + B th.1 th.2 ∂μ) = 0 := by
    have hadd : Integrable (fun th : ℝ × ℝ => A th.1 th.2 + B th.1 th.2)
        ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := hA.add hB
    change (∫ th : ℝ × ℝ, A th.1 th.2 + B th.1 th.2
      ∂(volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) = 0
    rw [integral_prod_symm _ hadd]
    calc
      _ = ∫ h : ℝ, (0 : ℝ) ∂volume.restrict (Set.Ioo (0 : ℝ) 1) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
        exact htime h hh
      _ = 0 := by simp
  rw [integral_sub hB hA] at hdiff
  rw [integral_add hA hB] at hsum
  constructor <;> linarith

end CPhysOriginalMixedDensityCancellation185
