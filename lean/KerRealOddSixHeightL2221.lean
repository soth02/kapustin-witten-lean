import KerRealOddSixRawRows205
import KerRealTraceEnergy776
import KerRealEvenSixDefectSmoothness1227

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixHeightL2221
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports


theorem pair_norm_sq (v : PairValue) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem divided_pair_norm (g h : SpatialPoint → ℝ) (z : SpatialPoint) :
    ‖heightDivide 1 (fun q => pair (g q) (h q)) z‖^2 =
      (g z / z 2)^2 + (h z / z 2)^2 := by
  rw [pair_norm_sq]
  simp [heightDivide, pair, div_eq_inv_mul]

theorem scaled_bound (s x y E : ℝ) (hs : s^2 = 1/2)
    (h : (s*x/y)^2 ≤ E) : (x/y)^2 ≤ 2*E := by
  have heq : (s*x/y)^2 = s^2*(x/y)^2 := by ring
  rw [heq, hs] at h
  linarith

theorem sqrt_inv_sq : ((Real.sqrt 2)⁻¹)^2 = (1/2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem slot0_bound (f : Field) (z : SpatialPoint) :
    (co 4 0 f z / z 2)^2 ≤ 1 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  have h := KerRealTraceEnergy776.slot_energy_le (decode (proj 4 f)) z (1,(1,0)) 2
  have h' := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  simp only [sliceCoefficient, KerRealOddSixRawRows205.decode_proj4] at h'
  simpa [KerRealOddSixRawRows205.decode_proj4] using h'

theorem slot1_bound (f : Field) (z : SpatialPoint) :
    (co 4 1 f z / z 2)^2 ≤ 1 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  have h := KerRealTraceEnergy776.slot_energy_le (decode (proj 4 f)) z (1,(2,0)) 2
  have h' := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  simp only [sliceCoefficient, KerRealOddSixRawRows205.decode_proj4] at h'
  simpa [KerRealOddSixRawRows205.decode_proj4] using h'

theorem slot2_bound (f : Field) (z : SpatialPoint) :
    (co 4 2 f z / z 2)^2 ≤ 2 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  have h := KerRealTraceEnergy776.slot_energy_le (decode (proj 4 f)) z (0,(1,1)) 2
  have h' := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  simp only [sliceCoefficient, KerRealOddSixRawRows205.decode_proj4] at h'
  apply scaled_bound (Real.sqrt 2)⁻¹ (co 4 2 f z) (z 2) _ sqrt_inv_sq
  simpa [KerRealOddSixRawRows205.decode_proj4] using h'

theorem slot3_bound (f : Field) (z : SpatialPoint) :
    (co 4 3 f z / z 2)^2 ≤ 2 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  have h := KerRealTraceEnergy776.slot_energy_le (decode (proj 4 f)) z (0,(1,2)) 2
  have h' := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  simp only [sliceCoefficient, KerRealOddSixRawRows205.decode_proj4] at h'
  apply scaled_bound (Real.sqrt 2)⁻¹ (co 4 3 f z) (z 2) _ sqrt_inv_sq
  simpa [KerRealOddSixRawRows205.decode_proj4] using h'

theorem slot4_bound (f : Field) (z : SpatialPoint) :
    (co 4 4 f z / z 2)^2 ≤ 2 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  have h := KerRealTraceEnergy776.slot_energy_le (decode (proj 4 f)) z (1,(0,1)) 2
  have h' := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  simp only [sliceCoefficient, KerRealOddSixRawRows205.decode_proj4] at h'
  apply scaled_bound (Real.sqrt 2)⁻¹ (co 4 4 f z) (z 2) _ sqrt_inv_sq
  simpa [KerRealOddSixRawRows205.decode_proj4] using h'

theorem slot5_bound (f : Field) (z : SpatialPoint) :
    (co 4 5 f z / z 2)^2 ≤ 2 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  have h := KerRealTraceEnergy776.slot_energy_le (decode (proj 4 f)) z (1,(0,2)) 2
  have h' := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  simp only [sliceCoefficient, KerRealOddSixRawRows205.decode_proj4] at h'
  apply scaled_bound (Real.sqrt 2)⁻¹ (co 4 5 f z) (z 2) _ sqrt_inv_sq
  simpa [KerRealOddSixRawRows205.decode_proj4] using h'

theorem oddB_bound (f : Field) (z : SpatialPoint) :
    ‖heightDivide 1 (oddB f) z‖^2 ≤ 2 *
      KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  change ‖heightDivide 1 (fun q => pair (co 4 0 f q) (co 4 1 f q)) z‖^2 ≤ 2 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z
  rw [divided_pair_norm (co 4 0 f) (co 4 1 f)]
  have h0 := slot0_bound f z
  have h1 := slot1_bound f z
  linarith

theorem oddC_bound (f : Field) (z : SpatialPoint) :
    ‖heightDivide 1 (oddC f) z‖^2 ≤ 4 *
      KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  change ‖heightDivide 1 (fun q => pair (co 4 2 f q) (co 4 3 f q)) z‖^2 ≤ 4 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z
  rw [divided_pair_norm (co 4 2 f) (co 4 3 f)]
  have h0 := slot2_bound f z
  have h1 := slot3_bound f z
  linarith

theorem oddK_bound (f : Field) (z : SpatialPoint) :
    ‖heightDivide 1 (oddK f) z‖^2 ≤ 4 *
      KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z := by
  change ‖heightDivide 1 (fun q => pair (co 4 4 f q) (co 4 5 f q)) z‖^2 ≤ 4 * KWA3SliceEnergy.spatialDensity (decode (proj 4 f)) z
  rw [divided_pair_norm (co 4 4 f) (co 4 5 f)]
  have h0 := slot4_bound f z
  have h1 := slot5_bound f z
  linarith

theorem divided_pair_aesm (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (i j : ℕ) :
    AEStronglyMeasurable (heightDivide 1 (fun z => pair (co 4 i f z) (co 4 j f z)))
      spatialMeasure := by
  have hcE := (KerRealDefectCalculus1227.pair_smooth
    (KerRealDefectCalculus1227.co_smooth hf 4 i)
    (KerRealDefectCalculus1227.co_smooth hf 4 j)).continuousOn
  have hinv : ContinuousOn (fun z : SpatialPoint => (z 2 ^ 1)⁻¹) spatialH :=
    ((continuous_apply 2).pow 1).continuousOn.inv₀
      (fun z hz => pow_ne_zero 1 (show (0 : ℝ) < z 2 from hz).ne')
  have hc : ContinuousOn (heightDivide 1 (fun z => pair (co 4 i f z) (co 4 j f z)))
      spatialH := hinv.smul hcE
  have hms : MeasurableSet spatialH :=
    measurableSet_lt measurable_const (measurable_pi_apply 2)
  exact hc.aestronglyMeasurable hms

attribute [local irreducible] KWA3SliceEnergy.spatialDensity

theorem odd6_heightDivide_memLp221 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity
      (decode (proj 4 f)) z) spatialMeasure) :
    MemLp (heightDivide 1 (oddB f)) 2 spatialMeasure ∧
    MemLp (heightDivide 1 (oddC f)) 2 spatialMeasure ∧
    MemLp (heightDivide 1 (oddK f)) 2 spatialMeasure := by
  have hmB : AEStronglyMeasurable (heightDivide 1 (oddB f)) spatialMeasure :=
    divided_pair_aesm f hf 0 1
  have hB : MemLp (heightDivide 1 (oddB f)) 2 spatialMeasure := by
    rw [memLp_two_iff_integrable_sq_norm hmB]
    refine Integrable.mono' (hE.const_mul 2) (hmB.norm.pow 2) (ae_of_all _ (fun z => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact oddB_bound f z
  have hmC : AEStronglyMeasurable (heightDivide 1 (oddC f)) spatialMeasure :=
    divided_pair_aesm f hf 2 3
  have hC : MemLp (heightDivide 1 (oddC f)) 2 spatialMeasure := by
    rw [memLp_two_iff_integrable_sq_norm hmC]
    refine Integrable.mono' (hE.const_mul 4) (hmC.norm.pow 2) (ae_of_all _ (fun z => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact oddC_bound f z
  have hmK : AEStronglyMeasurable (heightDivide 1 (oddK f)) spatialMeasure :=
    divided_pair_aesm f hf 4 5
  have hK : MemLp (heightDivide 1 (oddK f)) 2 spatialMeasure := by
    rw [memLp_two_iff_integrable_sq_norm hmK]
    refine Integrable.mono' (hE.const_mul 4) (hmK.norm.pow 2) (ae_of_all _ (fun z => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact oddK_bound f z
  exact ⟨hB,hC,hK⟩

end KerRealOddSixHeightL2221
