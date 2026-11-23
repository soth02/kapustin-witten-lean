import Input3TorusCover
import Input3CubeHaar
import Input3SmoothPeriodicTests

open Function MeasureTheory Set CubeOrthogonality1160 Input3SmoothPeriodicTests
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Input3CubeTorus

/-- The positive cube coefficient is the negative-index coefficient on the probability
torus. Scaling all three coordinates contributes the single inverse-volume factor. -/
theorem cube_coefficient (f : Tangent → ℂ) (hc : Continuous f)
    (hp : ∀ x j, f (x + Pi.single j (6 : ℝ)) = f x) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (descended f hc hp) (-n) = coefficient f n := by
  let g (t : Torus) := UnitAddTorus.mFourier n t * descended f hc hp t
  have cg : Continuous g := (UnitAddTorus.mFourier n).continuous.mul (descended f hc hp).continuous
  let μ := Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have hm : MeasurePreserving unitCover (volume.restrict (Q (1/2))) μ := Input3CubeHaar.unit_cover_preserves
  have hi : (∫ t, g t ∂μ) = ∫ x in Q (1/2), g (unitCover x) := by
    rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable cg.aestronglyMeasurable
  unfold UnitAddTorus.mFourierCoeff
  simp only [neg_neg, smul_eq_mul]
  change (∫ t, g t ∂μ) = coefficient f n
  rw [hi]
  have he (x : Tangent) : g (unitCover x) = phase 3 n ((6 : ℝ) • x) * f ((6 : ℝ) • x) := by
    simp only [g, character_scale, descended_apply]
  simp_rw [he]
  exact Input3CubeHaar.scaled_cube_integral (fun x => phase 3 n x * f x)

private theorem neg_expansion (F : C(Torus,ℂ)) (h : Summable (UnitAddTorus.mFourierCoeff F)) (z : Torus) :
    HasSum (fun n : Fin 3 → ℤ => UnitAddTorus.mFourierCoeff F (-n) * UnitAddTorus.mFourier (-n) z) (F z) := by
  let b (n : Fin 3 → ℤ) : ℂ := UnitAddTorus.mFourierCoeff F n * UnitAddTorus.mFourier n z
  have hb : HasSum b (F z) := UnitAddTorus.hasSum_mFourier_series_apply_of_summable h z
  exact ((Equiv.neg (Fin 3 → ℤ)).hasSum_iff (f := b)).2 hb

/-- For a continuous genuinely period-six function, absolute summability of its true
coefficients recovers its value at every point, including every face of the period cell. -/
theorem cube_reconstruction (f : Tangent → ℂ) (hc : Continuous f)
    (hp : ∀ x j, f (x + Pi.single j (6 : ℝ)) = f x)
    (hs : Summable (coefficient f)) (r : Tangent) :
    HasSum (fun n => coefficient f n * (starRingEnd ℂ) (phase 3 n r)) (f r) := by
  let F := descended f hc hp
  have hn (n : Fin 3 → ℤ) : UnitAddTorus.mFourierCoeff F n = coefficient f (-n) := by
    simpa only [neg_neg] using cube_coefficient f hc hp (-n)
  have hF : Summable (UnitAddTorus.mFourierCoeff F) := by
    have heq : UnitAddTorus.mFourierCoeff F = coefficient f ∘ (Equiv.neg (Fin 3 → ℤ)) := funext hn
    rw [heq]
    exact (Equiv.neg (Fin 3 → ℤ)).summable_iff.mpr hs
  let x := ((6 : ℝ)⁻¹) • r
  have hx : (6 : ℝ) • x = r := smul_inv_smul₀ (by norm_num) r
  have H' := neg_expansion F hF (unitCover x)
  have he (n : Fin 3 → ℤ) : UnitAddTorus.mFourier (-n) (unitCover x) =
      (starRingEnd ℂ) (phase 3 n r) := by
    rw [UnitAddTorus.mFourier_neg, character_scale, hx]
  have hem : F (unitCover x) = f r := (descended_apply f hc hp x).trans (congrArg f hx)
  rw [← hem]
  apply H'.congr_fun
  intro n
  rw [hn, neg_neg, he]

end Input3CubeTorus
