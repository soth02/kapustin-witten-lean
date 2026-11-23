import KerRealPoissonProfile1050
import KerRealRadialLaplacian1025
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
namespace KerRealScaledProfileSmooth1057
open KWA3StaticSlices KerRealPoissonProfile1050 KerRealRadialLaplacian1025

/-- The Euclidean squared radius `radialQ z = ∑ j : Fin 3, z j ^ 2` is globally smooth. -/
theorem radialQ_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) radialQ := by
  unfold radialQ
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2

/-- For every scale `a`, the dilated spatial profile is globally smooth. -/
theorem scaled_profile_contDiff (a : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => (a ^ 3)⁻¹ * profile1045 (radialQ z / a ^ 2)) :=
  contDiff_const.mul (profile1045_contDiff.comp (radialQ_contDiff.div_const (a ^ 2)))

/-- For `0 < a`, the dilated spatial profile vanishes whenever `a ^ 2 ≤ radialQ z`. -/
theorem scaled_profile_eq_zero_of_sq_le (a : ℝ) (ha : 0 < a) (z : SpatialPoint)
    (hz : a ^ 2 ≤ radialQ z) :
    (a ^ 3)⁻¹ * profile1045 (radialQ z / a ^ 2) = 0 := by
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have h1 : 1 ≤ radialQ z / a ^ 2 := (one_le_div ha2).mpr hz
  rw [profile1045_eq_zero_of_one_le h1, mul_zero]

/-- Each coordinate square is bounded by `radialQ z`. -/
theorem coord_sq_le_radialQ (z : SpatialPoint) (j : Fin 3) : z j ^ 2 ≤ radialQ z := by
  unfold radialQ
  exact Finset.single_le_sum (f := fun i : Fin 3 => z i ^ 2) (fun i _ => sq_nonneg (z i))
    (Finset.mem_univ j)

/-- If `0 ≤ a` and `radialQ z ≤ a ^ 2`, then `‖z‖ ≤ a` in the Pi sup norm. -/
theorem norm_le_of_radialQ_le_sq {a : ℝ} (ha : 0 ≤ a) {z : SpatialPoint}
    (hz : radialQ z ≤ a ^ 2) : ‖z‖ ≤ a := by
  rw [pi_norm_le_iff_of_nonneg ha]
  intro j
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq ((coord_sq_le_radialQ z j).trans hz) ha

/-- The topological support of the dilated spatial profile is contained in `{z | radialQ z ≤ a ^ 2}`. -/
theorem tsupport_scaled_profile_subset_sublevel (a : ℝ) (ha : 0 < a) :
    tsupport (fun z : SpatialPoint => (a ^ 3)⁻¹ * profile1045 (radialQ z / a ^ 2)) ⊆
      {z : SpatialPoint | radialQ z ≤ a ^ 2} := by
  refine closure_minimal ?_ (isClosed_le radialQ_contDiff.continuous continuous_const)
  intro z hz
  change radialQ z ≤ a ^ 2
  by_contra hlt
  exact hz (scaled_profile_eq_zero_of_sq_le a ha z (by linarith))

/-- The closed `radialQ`-sublevel `{z | radialQ z ≤ a ^ 2}` lies inside `Metric.closedBall 0 a`. -/
theorem sublevel_radialQ_subset_closedBall (a : ℝ) (ha : 0 ≤ a) :
    {z : SpatialPoint | radialQ z ≤ a ^ 2} ⊆ Metric.closedBall (0 : SpatialPoint) a := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  exact norm_le_of_radialQ_le_sq ha hz

/-- The topological support of the dilated spatial profile lies inside `Metric.closedBall 0 a`. -/
theorem tsupport_scaled_profile_subset_closedBall (a : ℝ) (ha : 0 < a) :
    tsupport (fun z : SpatialPoint => (a ^ 3)⁻¹ * profile1045 (radialQ z / a ^ 2)) ⊆
      Metric.closedBall (0 : SpatialPoint) a :=
  (tsupport_scaled_profile_subset_sublevel a ha).trans
    (sublevel_radialQ_subset_closedBall a ha.le)

/-- The dilated spatial profile has compact support. -/
theorem hasCompactSupport_scaled_profile (a : ℝ) (ha : 0 < a) :
    HasCompactSupport (fun z : SpatialPoint => (a ^ 3)⁻¹ * profile1045 (radialQ z / a ^ 2)) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : SpatialPoint) a)
    (isClosed_tsupport _) (tsupport_scaled_profile_subset_closedBall a ha)

theorem scaled_profile_smooth_support (a : ℝ) (ha : 0 < a) :
    let rho : SpatialPoint → ℝ := fun z =>
      (a ^ 3)⁻¹ * profile1045 (radialQ z / a ^ 2)
    ContDiff ℝ (∞ : WithTop ℕ∞) rho ∧
      tsupport rho ⊆ Metric.closedBall (0 : SpatialPoint) a ∧
      HasCompactSupport rho := by
  exact ⟨scaled_profile_contDiff a, tsupport_scaled_profile_subset_closedBall a ha,
    hasCompactSupport_scaled_profile a ha⟩
end KerRealScaledProfileSmooth1057
