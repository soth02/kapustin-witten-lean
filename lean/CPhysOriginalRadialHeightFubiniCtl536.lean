import CPhysOriginalRadialHeightFubiniApplication113
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysOriginalRadialHeightFubiniCtl536

theorem closed_radius_faces (lo hi h : ℝ) (hlohi : lo < hi) :
    (lo, h) ∈ Set.Icc lo hi ×ˢ (Set.univ : Set ℝ) ∧
    (hi, h) ∈ Set.Icc lo hi ×ˢ (Set.univ : Set ℝ) ∧
    (lo - 1, h) ∉ Set.Icc lo hi ×ˢ (Set.univ : Set ℝ) := by
  refine ⟨⟨⟨le_rfl, hlohi.le⟩, Set.mem_univ _⟩,
    ⟨⟨hlohi.le, le_rfl⟩, Set.mem_univ _⟩, ?_⟩
  intro hm
  have hbad : lo ≤ lo - 1 := hm.1.1
  linarith

theorem strict_height_faces :
    ((0, (1 / 2 : ℝ)) : ℝ × ℝ) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 ∧
    ((0, (0 : ℝ)) : ℝ × ℝ) ∉ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 ∧
    ((0, (1 : ℝ)) : ℝ × ℝ) ∉ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  norm_num

theorem legal_extension_at_pole (g : KWCPhys363.P) :
    KWCPhys363.extend g 1 = g ⟨1, by norm_num, le_refl 1⟩ := by
  simp [KWCPhys363.extend]

theorem illegal_extension_at_equator (g : KWCPhys363.P) :
    KWCPhys363.extend g 0 = 0 := by
  simp [KWCPhys363.extend]

theorem conjugation_nonzero_fixture :
    (starRingEnd ℂ Complex.I * Complex.I).re = 1 ∧
      (Complex.I * Complex.I).re ≠ 1 := by
  norm_num [Complex.star_def]

theorem euclidean_square_vs_pi_norm :
    KWCPhys363.square (1 : KWCPhys363.C24) = 24 ∧
      ‖(1 : KWCPhys363.C24)‖ ^ 2 = 1 := by
  simp [KWCPhys363.square]

theorem original_consumer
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

theorem changed_integral_value_refuted (n : ℤ) :
    ¬ ((∫ th : ℝ × ℝ,
      (∑ k : Fin 24,
        starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof 0 n th.1) th.2 k) *
          KWCPhys363.radialDeriv 0 n th.1 th.2 k).re
        ∂((volume : Measure ℝ).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) = 1) := by
  have hz := (CPhysOriginalRadialHeightFubiniApplication113.zero_original_application n).2
  rw [hz]
  norm_num

theorem zero_original_all_faces (n : ℤ) (t : ℝ) :
    (∑ k : Fin 24,
      starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof 0 n t) 0 k) *
        KWCPhys363.radialDeriv 0 n t 0 k).re = 0 ∧
    (∑ k : Fin 24,
      starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof 0 n t) 1 k) *
        KWCPhys363.radialDeriv 0 n t 1 k).re = 0 :=
  ⟨CPhysOriginalRadialHeightFubiniApplication113.zero_original_current n (t, 0),
   CPhysOriginalRadialHeightFubiniApplication113.zero_original_current n (t, 1)⟩

end CPhysOriginalRadialHeightFubiniCtl536
