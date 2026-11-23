import QuarterGeometry988
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory Set
namespace KerRealAffineVolume995
noncomputable def ball908 (c : SpatialPoint) (R : ℝ) : Set SpatialPoint :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j-c j)^2) < R^2}

theorem ball_body995 (c : SpatialPoint) (R : ℝ) :
    ball908 c R = KerRealP7InteriorGradient915.ball908 c R := rfl

/-- The literal ball is measurable (accepted917 openness). -/
theorem ball_measurable995 (c : SpatialPoint) (R : ℝ) : MeasurableSet (ball908 c R) := by
  rw [ball_body995]
  exact (KerRealP7InteriorGradient915.isOpen_ball908 c R).measurableSet

/-- The unit ball is the exact preimage of the quarter-height ball (accepted988 image
plus injectivity of the nonzero dilation). -/
theorem ball_preimage995 (c : SpatialPoint) (hc : 0 < c 2) :
    (fun q : SpatialPoint => c + (c 2 / 4) • q) ⁻¹' ball908 c (c 2 / 4) = ball908 0 1 := by
  have hr : (c 2 / 4) ≠ 0 := (by positivity : (0 : ℝ) < c 2 / 4).ne'
  have hinj : Function.Injective (fun q : SpatialPoint => c + (c 2 / 4) • q) := by
    intro x y hxy
    have h' : (c 2 / 4) • x = (c 2 / 4) • y := add_left_cancel hxy
    exact smul_right_injective SpatialPoint hr h'
  rw [ball_body995, ball_body995,
    ← KerRealQuarterHeightGeometry988.quarter_ball_image988 c hc,
    Set.preimage_image_eq _ hinj]

/-- Pulling the target-ball indicator back along the affine map gives the unit-ball indicator. -/
theorem affine_indicator995 (c : SpatialPoint) (hc : 0 < c 2) (g : SpatialPoint → ℝ) :
    (ball908 0 1).indicator (fun q => g (c + (c 2 / 4) • q)) =
      fun q => (ball908 c (c 2 / 4)).indicator g (c + (c 2 / 4) • q) := by
  funext q
  rw [← ball_preimage995 c hc]
  exact Set.indicator_comp_right (fun q : SpatialPoint => c + (c 2 / 4) • q)

/-- Translation does not change genuine integrability for product Lebesgue volume. -/
theorem translate_integrable995 (a : SpatialPoint) (f : SpatialPoint → ℝ) :
    Integrable (fun x => f (a + x)) volume ↔ Integrable f volume := by
  refine ⟨fun hf => ?_, fun hf => hf.comp_add_left a⟩
  have h := hf.comp_add_left (-a)
  simpa only [add_neg_cancel_left] using h

theorem affine_setIntegral994 (c : SpatialPoint) (hc : 0 < c 2)
    (g : SpatialPoint → ℝ) :
    (∫ q in ball908 0 1, g (c + (c 2 / 4) • q) ∂volume) =
      ((c 2 / 4)^3)⁻¹ * (∫ z in ball908 c (c 2 / 4), g z ∂volume) := by
  have hr : 0 < c 2 / 4 := by positivity
  calc (∫ q in ball908 0 1, g (c + (c 2 / 4) • q) ∂volume)
      = ∫ q, (ball908 c (c 2 / 4)).indicator g (c + (c 2 / 4) • q) ∂volume := by
        rw [← integral_indicator (ball_measurable995 0 1), affine_indicator995 c hc g]
    _ = |((c 2 / 4) ^ Module.finrank ℝ SpatialPoint)⁻¹| •
          ∫ x, (ball908 c (c 2 / 4)).indicator g (c + x) ∂volume :=
        Measure.integral_comp_smul (μ := volume)
          (fun x => (ball908 c (c 2 / 4)).indicator g (c + x)) (c 2 / 4)
    _ = ((c 2 / 4)^3)⁻¹ * ∫ x, (ball908 c (c 2 / 4)).indicator g x ∂volume := by
        rw [integral_add_left_eq_self (μ := volume) ((ball908 c (c 2 / 4)).indicator g) c,
          Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
    _ = ((c 2 / 4)^3)⁻¹ * (∫ z in ball908 c (c 2 / 4), g z ∂volume) := by
        rw [integral_indicator (ball_measurable995 c (c 2 / 4))]

theorem affine_integrableOn994 (c : SpatialPoint) (hc : 0 < c 2)
    (g : SpatialPoint → ℝ) :
    IntegrableOn (fun q => g (c + (c 2 / 4) • q)) (ball908 0 1) volume ↔
      IntegrableOn g (ball908 c (c 2 / 4)) volume := by
  have hr : (c 2 / 4) ≠ 0 := (by positivity : (0 : ℝ) < c 2 / 4).ne'
  rw [← integrable_indicator_iff (ball_measurable995 0 1),
    ← integrable_indicator_iff (ball_measurable995 c (c 2 / 4)), affine_indicator995 c hc g]
  exact (integrable_comp_smul_iff volume
    (fun x => (ball908 c (c 2 / 4)).indicator g (c + x)) hr).trans
    (translate_integrable995 c ((ball908 c (c 2 / 4)).indicator g))
end KerRealAffineVolume995
