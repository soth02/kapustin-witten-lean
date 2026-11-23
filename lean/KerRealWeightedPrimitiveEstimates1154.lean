import KerRealProjectedHardy916
import KerRealLiteralReconstruction1106
import KerRealStrandDistanceWeightRatio1140
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealWeightedPrimitiveEstimates1154
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation KWMinimumTarget
open MeasureTheory Set
open scoped ContDiff ENNReal

theorem pair_le_proj1154 (f : Field) (z : SpatialPoint) :
    ‖pair (co 3 2 f z) (-co 3 3 f z)‖ ≤ ‖proj 3 f z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [KerRealOddFourCurrent902.pair_norm_sq, KerRealOddFourCurrent902.proj3_norm_sq]
  nlinarith [sq_nonneg (co 3 0 f z), sq_nonneg (co 3 1 f z)]

theorem field_hardy1154 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure) :
    Integrable (fun z => ‖proj 3 f z‖^2 / (z 2)^2) spatialMeasure := by
  simpa only [KerRealProjectedHardy916.coeff_norm_sq916] using
    KerRealProjectedHardy916.projected_hardy916 f hf hE

noncomputable def dilate1154 (t : ℝ) (z : SpatialPoint) : SpatialPoint :=
  liftHeight z (t * z 2)

theorem dilate_continuous1154 (t : ℝ) : Continuous (dilate1154 t) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const.mul (continuous_apply 2)

theorem dilate_mem1154 (t : ℝ) (ht : 0 < t) (z : SpatialPoint) :
    dilate1154 t z ∈ spatialH ↔ z ∈ spatialH := by
  change 0 < t * z 2 ↔ 0 < z 2
  exact mul_pos_iff_of_pos_left ht

theorem dilate_map_volume1154 (t : ℝ) (ht : 0 < t) :
    Measure.map (dilate1154 t) (volume : Measure SpatialPoint) =
      ENNReal.ofReal t⁻¹ • volume := by
  let D : Fin 3 → ℝ := ![1,1,t]
  have hdet : Matrix.det (Matrix.diagonal D) = t := by
    simp [Matrix.det_diagonal, D, Fin.prod_univ_succ]
  have heq : (Matrix.toLin' (Matrix.diagonal D) : SpatialPoint → SpatialPoint) =
      dilate1154 t := by
    funext z
    ext i
    fin_cases i <;> simp [Matrix.diagonal_toLin', D, dilate1154, liftHeight]
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (hdet.trans_ne ht.ne')
  rw [heq, hdet, abs_of_pos (inv_pos.mpr ht)] at h
  exact h

theorem dilate_map_spatial1154 (t : ℝ) (ht : 0 < t) :
    Measure.map (dilate1154 t) spatialMeasure =
      ENNReal.ofReal t⁻¹ • spatialMeasure := by
  have hm := (dilate_continuous1154 t).measurable
  have hH : MeasurableSet spatialH :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  ext s hs
  have heq : dilate1154 t ⁻¹' s ∩ spatialH =
      dilate1154 t ⁻¹' (s ∩ spatialH) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, dilate_mem1154 t ht]
  rw [Measure.map_apply hm hs, spatialMeasure, Measure.restrict_apply (hm hs), heq,
    ← Measure.map_apply hm (hs.inter hH), dilate_map_volume1154 t ht,
    Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hs]

theorem lintegral_dilate1154 (g : SpatialPoint → ℝ≥0∞) (hg : Measurable g)
    (t : ℝ) (ht : 0 < t) :
    (∫⁻ z, g (dilate1154 t z) ∂spatialMeasure) =
      ENNReal.ofReal t⁻¹ * ∫⁻ z, g z ∂spatialMeasure := by
  rw [← lintegral_map hg (dilate_continuous1154 t).measurable,
    dilate_map_spatial1154 t ht, lintegral_smul_measure]
  rfl

/-- Cauchy--Schwarz in extended nonnegative reals; no finiteness premise. -/
theorem lintegral_mul_sq1154 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ x, u x * v x ∂μ)^2 ≤
      (∫⁻ x, (u x)^2 ∂μ) * ∫⁻ x, (v x)^2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show Real.HolderConjugate 2 2 from by norm_num [Real.holderConjugate_iff]) hu hv
  have h2 := pow_le_pow_left' h 2
  convert h2 using 1 <;>
    simp only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] <;> norm_num

end KerRealWeightedPrimitiveEstimates1154
