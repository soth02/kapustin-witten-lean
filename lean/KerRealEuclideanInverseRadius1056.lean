import KerRealCubeInverseNormMass1053
import KerRealRadialLaplacian1025
import Mathlib.Data.Real.Sqrt
set_option autoImplicit false
noncomputable section
namespace KerRealEuclideanInverseRadius1056
open KWA3StaticSlices KerRealRadialLaplacian1025 MeasureTheory
noncomputable def euclideanInverseRadius1056 (R : ℝ) (z : SpatialPoint) : ℝ :=
  if 0 < radialQ z ∧ radialQ z < R ^ 2 then (Real.sqrt (radialQ z))⁻¹ else 0

/-- The Euclidean sum of squares `radialQ z = ∑ j : Fin 3, z j ^ 2` is nonnegative everywhere. -/
theorem radialQ_nonneg (z : SpatialPoint) : 0 ≤ radialQ z := by
  simp only [radialQ, Fin.sum_univ_three]
  positivity

/-- Each coordinate square is bounded above by `radialQ z`. -/
theorem coord_sq_le_radialQ (z : SpatialPoint) (j : Fin 3) :
    z j ^ 2 ≤ radialQ z :=
  Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j)

/-- Each coordinate absolute value is bounded above by `Real.sqrt (radialQ z)`. -/
theorem coord_norm_le_sqrt_radialQ (z : SpatialPoint) (j : Fin 3) :
    ‖z j‖ ≤ Real.sqrt (radialQ z) := by
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (coord_sq_le_radialQ z j)

/-- On `SpatialPoint = Fin 3 → ℝ`, the native Pi sup norm satisfies `‖z‖ ≤ Real.sqrt (radialQ z)`. -/
theorem norm_le_sqrt_radialQ (z : SpatialPoint) :
    ‖z‖ ≤ Real.sqrt (radialQ z) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (radialQ z))).2
    (coord_norm_le_sqrt_radialQ z)

/-- Squaring `Real.sqrt (radialQ z)` recovers `radialQ z`. -/
theorem sq_sqrt_radialQ (z : SpatialPoint) :
    Real.sqrt (radialQ z) ^ 2 = radialQ z :=
  Real.sq_sqrt (radialQ_nonneg z)

/-- Sum-of-squares vanishing characterization on `SpatialPoint`: `radialQ z = 0 ↔ z = 0`. -/
theorem radialQ_eq_zero_iff (z : SpatialPoint) :
    radialQ z = 0 ↔ z = 0 := by
  refine ⟨fun hQ => norm_le_zero_iff.mp ?_, fun hz => by simp [hz, radialQ]⟩
  calc
    ‖z‖ ≤ Real.sqrt (radialQ z) := norm_le_sqrt_radialQ z
    _ = 0 := by rw [hQ, Real.sqrt_zero]

/-- Positive `radialQ z` implies positive Pi sup norm `0 < ‖z‖`. -/
theorem norm_pos_of_radialQ_pos {z : SpatialPoint} (hQ : 0 < radialQ z) :
    0 < ‖z‖ :=
  norm_pos_iff.mpr (fun hz => ne_of_gt hQ ((radialQ_eq_zero_iff z).mpr hz))

/-- For `0 < R`, `radialQ z < R ^ 2` implies `Real.sqrt (radialQ z) < R` and hence `‖z‖ < R`. -/
theorem norm_lt_of_radialQ_lt_sq {R : ℝ} (hR : 0 < R) {z : SpatialPoint}
    (hQ : radialQ z < R ^ 2) : ‖z‖ < R :=
  lt_of_le_of_lt (norm_le_sqrt_radialQ z) ((Real.sqrt_lt' hR).mpr hQ)

/-- The Pi-cube inverse-norm weight `cubeInverseNorm R` is nonnegative everywhere. -/
theorem cubeInverseNorm_nonneg (R : ℝ) (z : SpatialPoint) :
    0 ≤ KerRealCubeInverseNormMass1053.cubeInverseNorm R z := by
  unfold KerRealCubeInverseNormMass1053.cubeInverseNorm
  split_ifs
  · exact inv_nonneg.mpr (norm_nonneg z)
  · exact le_rfl

theorem euclideanInverseRadius_le_cube (R : ℝ) (hR : 0 < R) (z : SpatialPoint) :
    0 ≤ euclideanInverseRadius1056 R z ∧
      euclideanInverseRadius1056 R z ≤ KerRealCubeInverseNormMass1053.cubeInverseNorm R z := by
  by_cases hQ : 0 < radialQ z ∧ radialQ z < R ^ 2
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_of_radialQ_pos hQ.1
    have hnorm_lt : ‖z‖ < R := norm_lt_of_radialQ_lt_sq hR hQ.2
    have hnorm : 0 < ‖z‖ ∧ ‖z‖ < R := ⟨hnorm_pos, hnorm_lt⟩
    unfold euclideanInverseRadius1056 KerRealCubeInverseNormMass1053.cubeInverseNorm
    rw [if_pos hQ, if_pos hnorm]
    exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg (radialQ z)),
      inv_anti₀ hnorm_pos (norm_le_sqrt_radialQ z)⟩
  · unfold euclideanInverseRadius1056
    rw [if_neg hQ]
    exact ⟨le_rfl, cubeInverseNorm_nonneg R z⟩

/-- `radialQ` is continuous on `SpatialPoint = Fin 3 → ℝ`. -/
theorem continuous_radialQ : Continuous radialQ :=
  continuous_finset_sum Finset.univ (fun j _ => (continuous_apply j).pow 2)

/-- `radialQ` is Borel measurable on `SpatialPoint`. -/
theorem measurable_radialQ : Measurable radialQ :=
  continuous_radialQ.measurable

/-- The punctured Euclidean ball `{z | 0 < radialQ z ∧ radialQ z < R ^ 2}` is measurable. -/
theorem measurableSet_radialQ_Ioo (R : ℝ) :
    MeasurableSet {z : SpatialPoint | 0 < radialQ z ∧ radialQ z < R ^ 2} :=
  measurableSet_Ioo.preimage measurable_radialQ

/-- The piecewise weight `euclideanInverseRadius1056 R` is Borel measurable for every `R : ℝ`. -/
theorem measurable_euclideanInverseRadius1056 (R : ℝ) :
    Measurable (euclideanInverseRadius1056 R) :=
  Measurable.ite (measurableSet_radialQ_Ioo R)
    (Real.continuous_sqrt.measurable.comp measurable_radialQ).inv
    measurable_const

/-- For `0 < R`, `euclideanInverseRadius1056 R` is Lebesgue integrable on `SpatialPoint` by
domination under `KerRealCubeInverseNormMass1053.cubeInverseNorm R`. -/
theorem integrable_euclideanInverseRadius1056 (R : ℝ) (hR : 0 < R) :
    Integrable (euclideanInverseRadius1056 R) := by
  refine (KerRealCubeInverseNormMass1053.cubeInverseNorm_mass R hR).1.mono
    (measurable_euclideanInverseRadius1056 R).stronglyMeasurable.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun z => ?_)
  have hle := euclideanInverseRadius_le_cube R hR z
  rw [Real.norm_of_nonneg hle.1, Real.norm_of_nonneg (hle.1.trans hle.2)]
  exact hle.2

theorem euclideanInverseRadius_mass_bound (R : ℝ) (hR : 0 < R) :
    Integrable (euclideanInverseRadius1056 R) ∧
      0 ≤ (∫ z : SpatialPoint, euclideanInverseRadius1056 R z) ∧
      (∫ z : SpatialPoint, euclideanInverseRadius1056 R z) ≤ 12 * R ^ 2 := by
  have hint : Integrable (euclideanInverseRadius1056 R) :=
    integrable_euclideanInverseRadius1056 R hR
  have hcube := KerRealCubeInverseNormMass1053.cubeInverseNorm_mass R hR
  have hnonneg : 0 ≤ (∫ z : SpatialPoint, euclideanInverseRadius1056 R z) :=
    MeasureTheory.integral_nonneg (fun z => (euclideanInverseRadius_le_cube R hR z).1)
  have hle : (∫ z : SpatialPoint, euclideanInverseRadius1056 R z) ≤ 12 * R ^ 2 := by
    calc
      (∫ z : SpatialPoint, euclideanInverseRadius1056 R z) ≤
          ∫ z : SpatialPoint, KerRealCubeInverseNormMass1053.cubeInverseNorm R z :=
        MeasureTheory.integral_mono hint hcube.1
          (fun z => (euclideanInverseRadius_le_cube R hR z).2)
      _ = 12 * R ^ 2 := hcube.2
  exact ⟨hint, hnonneg, hle⟩
end KerRealEuclideanInverseRadius1056
