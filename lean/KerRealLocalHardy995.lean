import KerRealProjectedHardy916
import QuarterGeometry988
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealLocalHardy995
abbrev Four908 := EuclideanSpace ℝ (Fin 4)
noncomputable def ball908 (c : SpatialPoint) (R : ℝ) : Set SpatialPoint :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j-c j)^2) < R^2}
noncomputable def coeff908 (f : Field) (z : SpatialPoint) : Four908 :=
  (WithLp.equiv 2 _).symm (fun k => co 3 k.val f z)
noncomputable def hardy908 (f : Field) : ℝ :=
  Real.sqrt (∫ z, ‖coeff908 f z‖^2 / (z 2)^2 ∂spatialMeasure)

theorem coeff_body995 : coeff908 = KerRealProjectedHardy916.coeff916 := rfl
theorem ball_body995 (c : SpatialPoint) (R : ℝ) :
    ball908 c R = KerRealP7InteriorGradient915.ball908 c R := rfl

/-- The original quarter-height ball is open, hence measurable (via accepted917 openness). -/
theorem ball_measurable995 (c : SpatialPoint) (R : ℝ) : MeasurableSet (ball908 c R) := by
  rw [ball_body995]
  exact (KerRealP7InteriorGradient915.isOpen_ball908 c R).measurableSet

/-- Accepted988 height enclosure, restated for the local ball: positive height and the
upper height bound `z 2 < 5 * c 2 / 4`. -/
theorem ball_height995 (c z : SpatialPoint) (hc : 0 < c 2) (hz : z ∈ ball908 c (c 2 / 4)) :
    0 < z 2 ∧ z 2 < 5 * c 2 / 4 := by
  rw [ball_body995] at hz
  obtain ⟨h1, h2⟩ := KerRealQuarterHeightGeometry988.quarter_ball_height988 c z hc hz
  exact ⟨by linarith, h2⟩

theorem ball_subset995 (c : SpatialPoint) (hc : 0 < c 2) :
    ball908 c (c 2 / 4) ⊆ spatialH :=
  fun z hz => (ball_height995 c z hc hz).1

/-- Pointwise comparison on the ball: unweighted squared norm is at most the height factor
times the Hardy weight. -/
theorem pointwise995 (f : Field) (c z : SpatialPoint) (hc : 0 < c 2)
    (hz : z ∈ ball908 c (c 2 / 4)) :
    ‖coeff908 f z‖^2 ≤ (5 * c 2 / 4)^2 * (‖coeff908 f z‖^2 / (z 2)^2) := by
  obtain ⟨hz0, hz1⟩ := ball_height995 c z hc hz
  have hsq : 0 < (z 2)^2 := by positivity
  have hle : (z 2)^2 ≤ (5 * c 2 / 4)^2 := by nlinarith
  have hn : 0 ≤ ‖coeff908 f z‖^2 := sq_nonneg _
  rw [mul_div_assoc', le_div_iff₀ hsq]
  nlinarith

theorem local_hardy995 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z)
      spatialMeasure) (c : SpatialPoint) (hc : 0 < c 2) :
    IntegrableOn (fun z => ‖coeff908 f z‖^2) (ball908 c (c 2 / 4)) volume ∧
      (∫ z in ball908 c (c 2 / 4), ‖coeff908 f z‖^2 ∂volume) ≤
        (5 * c 2 / 4)^2 * (hardy908 f)^2 := by
  set B := ball908 c (c 2 / 4) with hBdef
  have hB : MeasurableSet B := ball_measurable995 c (c 2 / 4)
  have hBH : B ⊆ spatialH := ball_subset995 c hc
  -- accepted916 global weighted integrability on spatialMeasure = volume.restrict spatialH
  have hG : Integrable (fun z => ‖coeff908 f z‖^2 / (z 2)^2) spatialMeasure := by
    rw [coeff_body995]
    exact KerRealProjectedHardy916.projected_hardy916 f hf hE
  -- restricted-measure identification: (volume.restrict spatialH).restrict B = volume.restrict B
  have hmeas : spatialMeasure.restrict B = volume.restrict B := by
    unfold spatialMeasure
    exact Measure.restrict_restrict_of_subset hBH
  have hGB : IntegrableOn (fun z => ‖coeff908 f z‖^2 / (z 2)^2) B volume := by
    have h := hG.restrict (s := B)
    rwa [hmeas] at h
  have hKGB : IntegrableOn (fun z => (5 * c 2 / 4)^2 * (‖coeff908 f z‖^2 / (z 2)^2)) B volume :=
    hGB.const_mul _
  -- genuine local integrability, by measurable domination
  have hcont : ContinuousOn (fun z => ‖coeff908 f z‖^2) B := by
    rw [coeff_body995]
    exact ((KerRealProjectedHardy916.coeff_smooth916 f hf).continuousOn.mono hBH).norm.pow 2
  have hLoc : IntegrableOn (fun z => ‖coeff908 f z‖^2) B volume := by
    refine Integrable.mono' hKGB (hcont.aestronglyMeasurable hB) ?_
    refine ae_restrict_of_forall_mem hB ?_
    intro z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pointwise995 f c z hc hz
  refine ⟨hLoc, ?_⟩
  have hnn : 0 ≤ ∫ z, ‖coeff908 f z‖^2 / (z 2)^2 ∂spatialMeasure :=
    integral_nonneg fun z => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsqrt : (hardy908 f)^2 = ∫ z, ‖coeff908 f z‖^2 / (z 2)^2 ∂spatialMeasure := by
    unfold hardy908
    exact Real.sq_sqrt hnn
  have hsub : (∫ z in B, ‖coeff908 f z‖^2 / (z 2)^2 ∂volume) ≤
      ∫ z, ‖coeff908 f z‖^2 / (z 2)^2 ∂spatialMeasure := by
    rw [← hmeas]
    exact setIntegral_le_integral hG
      (Filter.Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hK : 0 ≤ (5 * c 2 / 4)^2 := sq_nonneg _
  calc (∫ z in B, ‖coeff908 f z‖^2 ∂volume)
      ≤ ∫ z in B, (5 * c 2 / 4)^2 * (‖coeff908 f z‖^2 / (z 2)^2) ∂volume :=
        setIntegral_mono_on hLoc hKGB hB fun z hz => pointwise995 f c z hc hz
    _ = (5 * c 2 / 4)^2 * ∫ z in B, ‖coeff908 f z‖^2 / (z 2)^2 ∂volume :=
        integral_const_mul _ _
    _ ≤ (5 * c 2 / 4)^2 * ∫ z, ‖coeff908 f z‖^2 / (z 2)^2 ∂spatialMeasure :=
        mul_le_mul_of_nonneg_left hsub hK
    _ = (5 * c 2 / 4)^2 * (hardy908 f)^2 := by rw [hsqrt]
end KerRealLocalHardy995
