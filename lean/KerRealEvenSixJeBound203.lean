import KerRealEvenSixBottomBound1161

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixJeBound203
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open KerRealEvenSixReconstruction1161 KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports
open KerRealStep5A5Completion754 KerRealTraceEnergy776 KerRealDyadicTrace776

/-- The third component of the even-six current is the inner pairing of the primitive
with its own integrand (796 `je`, `triple`; definitional unfolding only). -/
theorem je_two_eq (f : Field) (z : SpatialPoint) :
    je f z 2 = phi f z 0 * co 2 3 f z + phi f z 1 * co 2 2 f z := by
  simp [je, triple]

/-- Squared Euclidean norm of a pair value, coordinatewise (local; the 1161 namespace is not opened). -/
theorem pairValue_norm_sq (x : PairValue) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) x
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h

/-- Scalar assembly: Cauchy-Schwarz in the plane plus the two trace bounds. -/
theorem scalar_assembly (a b c d y E : ℝ) (hy : 0 < y) (hE : 0 ≤ E)
    (hab : a^2 + b^2 ≤ 12*y^3*E) (hc : c^2 ≤ 6*y*E) (hd : d^2 ≤ 6*y*E) :
    |a*c + b*d| ≤ 12*y^2*E := by
  have h1 : (a*c + b*d)^2 ≤ (a^2 + b^2)*(c^2 + d^2) := by
    nlinarith [sq_nonneg (a*d - b*c)]
  have hcd : c^2 + d^2 ≤ 12*y*E := by linarith
  have h2 : (a^2 + b^2)*(c^2 + d^2) ≤ (12*y^3*E)*(12*y*E) :=
    mul_le_mul hab hcd (by positivity) (by positivity)
  have h3 : (a*c + b*d)^2 ≤ (12*y^2*E)^2 := by
    have he : (12*y^3*E)*(12*y*E) = (12*y^2*E)^2 := by ring
    linarith
  exact abs_le_of_sq_le_sq h3 (by positivity)

theorem je_vertical_bound203 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    ∀ᵐ q : (Fin 2 → ℝ), ∀ y : ℝ, 0 < y →
      |je f ![q 0,q 1,y] 2| ≤ 12*y^2 *
        (∫ t, KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) ![q 0,q 1,t] ∂rayMeasure) := by
  let v := decode (proj 2 f)
  have hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH :=
    decode_smooth (proj 2 f) (proj_smooth 2 f hf)
  filter_upwards [(fibre_energy v hE).1,
    KerRealEvenSixBottomBound1161.primitive_bound_ae f hf hE] with q hq hP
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
  have hD := hslot (1, (0, 0)) y hy
  have hC := hslot (0, (3, 0)) y hy
  simp only [v, proj_two_three, proj_two_two] at hD hC
  have hPy := hP y hy
  change ‖phi f ![q 0,q 1,y]‖^2 ≤ 12*y^3*E at hPy
  rw [pairValue_norm_sq] at hPy
  rw [je_two_eq]
  change |phi f ![q 0,q 1,y] 0 * co 2 3 f ![q 0,q 1,y]
      + phi f ![q 0,q 1,y] 1 * co 2 2 f ![q 0,q 1,y]| ≤ 12*y^2*E
  exact scalar_assembly _ _ _ _ y E hy hEn hPy hD hC

end KerRealEvenSixJeBound203
