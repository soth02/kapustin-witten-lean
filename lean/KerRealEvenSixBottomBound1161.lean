import KerRealEvenSixReconstruction1161

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace KerRealEvenSixBottomBound1161
open KerRealEvenSixReconstruction1161 KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports
open KerRealStep5A5Completion754 KerRealTraceEnergy776 KerRealDyadicTrace776

theorem pair_norm_sq (r i : ℝ) : ‖pair r i‖^2 = r^2+i^2 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) (pair r i)
  simpa [Fin.sum_univ_two, pair, Real.norm_eq_abs, sq_abs] using h

/-- The actual original energy gives a.e. horizontal control at every positive height.
This is a bound for arbitrary smooth finite-energy fields, with no kernel or L2 premise. -/
theorem primitive_bound_ae (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    ∀ᵐ q : (Fin 2 → ℝ), ∀ y : ℝ, 0 < y →
      ‖phi f ![q 0,q 1,y]‖^2 ≤ 12*y^3 *
        (∫ t, KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) ![q 0,q 1,t] ∂rayMeasure) := by
  let v := decode (proj 2 f)
  have hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH :=
    decode_smooth (proj 2 f) (proj_smooth 2 f hf)
  filter_upwards [(fibre_energy v hE).1] with q hq
  let E : ℝ := ∫ t, KWA3SliceEnergy.spatialDensity v ![q 0,q 1,t] ∂rayMeasure
  have hEn : 0 ≤ E := integral_nonneg (fun _ => KWA3SliceEnergy.spatialDensity_nonneg _ _)
  have hslot (i : Slot) (s : ℝ) (hs : 0 < s) :
      (sliceCoefficient v ![q 0,q 1,s] i)^2 ≤ 6*s*E := by
    apply scalar_trace_bound (fibre_smooth v hv i q) hq
    · intro t ht
      rw [fibre_deriv]
      exact slot_energy_le v ![q 0,q 1,t] i 2
    · exact hs
  intro y hy
  have hnn : 0 ≤ 12*y*E := by positivity
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) y,
      ‖pair (co 2 3 f ![q 0,q 1,s]) (co 2 2 f ![q 0,q 1,s])‖ ≤ Real.sqrt (12*y*E) := by
    intro s hs
    rw [Set.uIoc_of_le hy.le] at hs
    have hD := hslot (1, (0, 0)) s hs.1
    have hC := hslot (0, (3, 0)) s hs.1
    simp only [v, proj_two_three, proj_two_two] at hD hC
    have hsum : ‖pair (co 2 3 f ![q 0,q 1,s]) (co 2 2 f ![q 0,q 1,s])‖^2 ≤ 12*y*E := by
      rw [pair_norm_sq]
      have hsy := mul_le_mul_of_nonneg_right hs.2 hEn
      nlinarith
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (12*y*E),
      norm_nonneg (pair (co 2 3 f ![q 0,q 1,s]) (co 2 2 f ![q 0,q 1,s]))]
  have hi : ‖phi f ![q 0,q 1,y]‖ ≤ Real.sqrt (12*y*E) * y := by
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [phi, primitive, sub_zero, abs_of_pos hy] using ht
  have hsq := (sq_le_sq₀ (norm_nonneg (phi f ![q 0,q 1,y]))
    (mul_nonneg (Real.sqrt_nonneg _) hy.le)).2 hi
  rw [mul_pow, Real.sq_sqrt hnn] at hsq
  change ‖phi f ![q 0,q 1,y]‖^2 ≤ 12*y^3*E
  nlinarith only [hsq]

/-- A genuine limit, not merely the totalized value at height zero.
The horizontal exceptional set is retained. -/
theorem primitive_bottom_tendsto_ae (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    ∀ᵐ q : (Fin 2 → ℝ), Tendsto (fun y : ℝ => phi f ![q 0,q 1,y])
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  filter_upwards [primitive_bound_ae f hf hE] with q hq
  let E : ℝ := ∫ t, KWA3SliceEnergy.spatialDensity (decode (proj 2 f))
    ![q 0,q 1,t] ∂rayMeasure
  have hEn : 0 ≤ E := integral_nonneg (fun _ => KWA3SliceEnergy.spatialDensity_nonneg _ _)
  have hc : Continuous (fun y : ℝ => Real.sqrt (12*y^3*E)) := by fun_prop
  have hlim : Tendsto (fun y : ℝ => Real.sqrt (12*y^3*E))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  have hb := hq y hy
  change ‖phi f ![q 0,q 1,y]‖^2 ≤ 12*y^3*E at hb
  have hn : 0 ≤ 12*y^3*E := by positivity
  nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (12*y^3*E),
    norm_nonneg (phi f ![q 0,q 1,y])]

end KerRealEvenSixBottomBound1161
