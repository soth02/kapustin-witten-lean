import KerRealGluedRepresentativeAE1068Consumer
import KerRealPoissonTestProducts1050
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory Set
open scoped ContDiff
namespace KerRealConditionalD7Assembly1073
theorem conditional_d7
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hloc : ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ Omega →
        Integrable (fun z => gs z * phi z) volume ∧
        Integrable (fun z => g z * phi z) volume ∧
        (∫ z : SpatialPoint, gs z * phi z) = ∫ z : SpatialPoint, g z * phi z) ∧
      (∀ k : SpatialPoint → ℝ, (∀ z ∉ Omega, k z = 0) →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) k Omega →
        (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → k z = g z) → k = gs) := by
  rcases KerRealGluedRepresentativeAE1068.glued_representative_ae Omega hOmega g hg hloc with
    ⟨gs, hgs_ext, hgs_smooth, hgs_ae⟩
  refine ⟨gs, hgs_ext, hgs_smooth, hgs_ae, ?_, ?_⟩
  · intro phi hphi hphi_c hphiOmega
    have hgs_loc : LocallyIntegrableOn gs Omega volume :=
      hgs_smooth.continuousOn.locallyIntegrableOn hOmega.measurableSet
    have hint_gs : Integrable (fun z => gs z * phi z) volume :=
      KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050
        Omega hOmega gs phi hgs_loc hphi.continuous hphi_c hphiOmega
    have hint_g : Integrable (fun z => g z * phi z) volume :=
      KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050
        Omega hOmega g phi hg hphi.continuous hphi_c hphiOmega
    have hae_mul : (fun z : SpatialPoint => gs z * phi z) =ᵐ[volume]
        (fun z : SpatialPoint => g z * phi z) := by
      filter_upwards [hgs_ae] with z hz
      show gs z * phi z = g z * phi z
      by_cases hzOmega : z ∈ Omega
      · rw [hz hzOmega]
      · have hz_not_tsupp : z ∉ tsupport phi := fun hts => hzOmega (hphiOmega hts)
        have hphi0 : phi z = 0 := image_eq_zero_of_nmem_tsupport hz_not_tsupp
        rw [hphi0, mul_zero, mul_zero]
    exact ⟨hint_gs, hint_g, integral_congr_ae hae_mul⟩
  · intro k hk_ext hk_smooth hk_ae
    exact KerRealGluedRepresentativeAE1068Consumer.unique_of_glued_representative_ae1068
      Omega hOmega g k gs hk_ext hk_smooth hk_ae hgs_ext hgs_smooth hgs_ae
end KerRealConditionalD7Assembly1073
