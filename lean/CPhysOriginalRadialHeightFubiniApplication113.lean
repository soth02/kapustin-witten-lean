import CPhysOriginalRadialHeightFubini113
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff
namespace CPhysOriginalRadialHeightFubiniApplication113

theorem consumer
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    let J : ℝ × ℝ → ℝ := fun th =>
      (∑ k : Fin 24,
        starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 k) *
          KWCPhys363.radialDeriv v n th.1 th.2 k).re
    Integrable J ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∫ th, J th ∂((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) = 0 :=
  CPhysOriginalRadialHeightFubini113.original_radial_pairing_height_integral_zero v hv n

theorem sliceCore_zero : KWA3SliceCore.SliceCore 0 := by
  have h0 : KWA3SliceCore.sliceValue (0 : KWA3StaticSlices.SliceCorrection) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact contDiff_const
  · rw [h0]; exact HasCompactSupport.zero
  · rw [h0]; intro z hz; simp [tsupport] at hz

theorem zero_original_application (n : ℤ) :
    let J : ℝ × ℝ → ℝ := fun th =>
      (∑ k : Fin 24,
        starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof 0 n th.1) th.2 k) *
          KWCPhys363.radialDeriv 0 n th.1 th.2 k).re
    Integrable J ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∫ th, J th ∂((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) = 0 :=
  consumer 0 sliceCore_zero n

theorem zero_original_current (n : ℤ) (th : ℝ × ℝ) :
    (∑ k : Fin 24,
      starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof 0 n th.1) th.2 k) *
        KWCPhys363.radialDeriv 0 n th.1 th.2 k).re = 0 := by
  have hp : ∀ t h, KWCPhys363.prof 0 n t h = 0 := by
    intro t h
    funext k
    simp [KWCPhys363.prof, KWCPhys363.sourceValue, KWCPhys363.mv]
  simp only [KWCPhys363.extend, hp]
  split_ifs <;> simp

end CPhysOriginalRadialHeightFubiniApplication113
