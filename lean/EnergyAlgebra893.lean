import KerRealCompactCurrentIntegral890
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation MeasureTheory Filter Set
open KerRealCovariantSquareCompletion882
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealTypeICompactGreenCompletion893

theorem young_direction (eta a : ℝ) (u v : FieldValue) :
    -2 * (eta * a * inner u v) ≤
      (eta^2 * ‖v‖^2) / 2 + 2 * a^2 * ‖u‖^2 := by
  have h : (0 : ℝ) ≤ inner (eta • v + (2*a) • u) (eta • v + (2*a) • u) :=
    real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  nlinarith only [h]

theorem young_current (d : Data) (f : Field) (eta : SpatialPoint → ℝ)
    (z : SpatialPoint) :
    -2 * (eta z * ∑ j : Fin 3,
      spatialCoordDeriv eta z j * inner (proj 0 f z) (covD d j (proj 0 f) z)) ≤
      ((eta z)^2 * (∑ j : Fin 3, ‖covD d j (proj 0 f) z‖^2)) / 2 +
        2 * cutoffError eta f z := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
    (fun j _ => young_direction (eta z) (spatialCoordDeriv eta z j)
      (proj 0 f z) (covD d j (proj 0 f) z))
  simp only [Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.sum_mul, cutoffError, mul_assoc] at h ⊢
  exact h

theorem absorption (A M B : ℝ) (hM : 0 ≤ M)
    (h : A + M ≤ A / 2 + 2 * B) : A ≤ 4 * B := by
  linarith

theorem factor_four_scalar_fixture :
    (4 : ℝ) ≤ 4 / 2 + 2 * 1 ∧ ¬ ((4 : ℝ) ≤ 1 * 1) := by norm_num

end KerRealTypeICompactGreenCompletion893
