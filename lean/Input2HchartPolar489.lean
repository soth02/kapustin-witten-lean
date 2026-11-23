import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2HchartPolar489

/-- The point `1` of the open ray `(0, ∞)`. -/
noncomputable abbrev rayOne : Set.Ioi (0 : ℝ) := ⟨1, Set.mem_Ioi.2 one_pos⟩

/-- `volumeIoiPow 2 (Iio 1) = ∫₀¹ r² dr = 1/3`, via `Measure.volumeIoiPow_apply_Iio` (n = 2, x = 1). -/
theorem volumeIoiPow_two_Iio_one :
    Measure.volumeIoiPow 2 (Set.Iio rayOne) = ENNReal.ofReal (1 / 3) := by
  rw [Measure.volumeIoiPow_apply_Iio]
  norm_num

theorem three_mul_ofReal_third : (3 : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The polar homeomorphism, specialised to `EuclideanSpace ℝ (Fin 3)` (`dim - 1 = 2`). -/
theorem measurePreserving_polar3 :
    MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod (Measure.volumeIoiPow 2)) := by
  have h := (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd
  simpa only [finrank_euclideanSpace_fin, Nat.reduceSub] using h

/-- Polar change of variables for an arbitrary (not necessarily measurable) `F ≥ 0`:
the origin is null, and the polar homeomorphism is a measurable embedding. -/
theorem lintegral_eq_polar (F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ x, F x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ∫⁻ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioi (0 : ℝ),
        F (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin 3)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod (Measure.volumeIoiPow 2)) := by
  calc ∫⁻ x, F x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))
      = ∫⁻ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), F x := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), F x
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑)) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl F).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioi (0 : ℝ) =>
            F (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin 3))))
            (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) x)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑)) := by
        refine lintegral_congr fun x => ?_
        have hx : (((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
            (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) x) :
              ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) : EuclideanSpace ℝ (Fin 3)) = x := by
          rw [Homeomorph.symm_apply_apply]
        exact congrArg F hx.symm
    _ = _ := measurePreserving_polar3.lintegral_comp_emb
          (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).measurableEmbedding
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioi (0 : ℝ) =>
            F (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin 3))))

/-- In polar coordinates the ball-cut ray-constant integrand separates. -/
theorem ball_indicator_polar (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞)
    (hhom : ∀ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r →
      g (r • (n : EuclideanSpace ℝ (Fin 3))) = g (n : EuclideanSpace ℝ (Fin 3)))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioi (0 : ℝ)) :
    (ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator g (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin 3))) =
      g (p.1 : EuclideanSpace ℝ (Fin 3)) * (Set.Iio rayOne).indicator 1 p.2 := by
  obtain ⟨n, r, hr⟩ := p
  have hr' : (0 : ℝ) < r := hr
  have hnorm : ‖r • (n : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr']
  by_cases h1 : r < 1
  · have hb : r • (n : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_ball_zero_iff, hnorm]; exact h1
    have hi : (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) ∈ Set.Iio rayOne := h1
    simp only
    rw [Set.indicator_of_mem hb, Set.indicator_of_mem hi, Pi.one_apply, mul_one, hhom n r hr']
  · have hb : r • (n : EuclideanSpace ℝ (Fin 3)) ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_ball_zero_iff, hnorm]; exact h1
    have hi : (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) ∉ Set.Iio rayOne := h1
    simp only
    rw [Set.indicator_of_not_mem hb, Set.indicator_of_not_mem hi, mul_zero]

theorem toSphere_lintegral_ray (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g)
    (hhom : ∀ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r →
      g (r • (n : EuclideanSpace ℝ (Fin 3))) = g (n : EuclideanSpace ℝ (Fin 3))) :
    ∫⁻ n, g (n : EuclideanSpace ℝ (Fin 3)) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      3 * ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g x := by
  rw [← lintegral_indicator measurableSet_ball, lintegral_eq_polar,
    lintegral_congr (ball_indicator_polar g hhom),
    lintegral_prod_mul (f := fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        g (n : EuclideanSpace ℝ (Fin 3))) (hg.comp measurable_subtype_coe).aemeasurable
      (measurable_one.indicator measurableSet_Iio).aemeasurable,
    lintegral_indicator_one measurableSet_Iio, volumeIoiPow_two_Iio_one,
    mul_left_comm, three_mul_ofReal_third, mul_one]

end Input2HchartPolar489
