import CutoffGradient743

set_option autoImplicit false
noncomputable section
namespace KerRealSeamA1A4743
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal Topology

theorem update_hasDerivAt (z : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => Function.update z j t)
      (spatialCoordinateVector j) (z j) := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases hk : k = j
  · subst k
    simpa [spatialCoordinateVector] using hasDerivAt_id (z j)
  · simpa [spatialCoordinateVector, Function.update_of_ne hk, Pi.single_eq_of_ne hk] using
      hasDerivAt_const (z j) (z k)

theorem cutoff_derivative_formula (n : ℕ) (z : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv (cutoff n) z j =
      deriv Real.smoothTransition (scale n * z 2 - 1) *
        (scale n * spatialCoordinateVector j 2) * radialBump n z +
      Real.smoothTransition (scale n * z 2 - 1) *
        ((scale n)⁻¹ * fderiv ℝ (radialBump 0) ((scale n)⁻¹ • z)
          (spatialCoordinateVector j)) := by
  have hu := update_hasDerivAt z j
  have hi := ((hasDerivAt_pi.mp hu (2 : Fin 3)).const_mul (scale n)).sub_const 1
  have ht : HasDerivAt (fun t : ℝ => Real.smoothTransition
      (scale n * Function.update z j t 2 - 1))
      (deriv Real.smoothTransition (scale n * z 2 - 1) *
        (scale n * spatialCoordinateVector j 2)) (z j) := by
    have ho : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (scale n * z 2 - 1))
        (scale n * Function.update z j (z j) 2 - 1) := by
      simpa only [Function.update_eq_self] using
        (((Real.smoothTransition.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) _).differentiable
          (by simp)) (scale n * z 2 - 1)).hasDerivAt
    exact ho.comp (z j) hi
  have hb : HasDerivAt (fun t : ℝ => radialBump 0
      ((scale n)⁻¹ • Function.update z j t))
      (fderiv ℝ (radialBump 0) ((scale n)⁻¹ • z)
        ((scale n)⁻¹ • spatialCoordinateVector j)) (z j) := by
    have ho : HasFDerivAt (radialBump 0)
        (fderiv ℝ (radialBump 0) ((scale n)⁻¹ • z))
        ((scale n)⁻¹ • Function.update z j (z j)) := by
      simpa only [Function.update_eq_self] using
        ((((radialBump 0).contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) _).differentiable
          (by simp)) ((scale n)⁻¹ • z)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt
      (l := (radialBump 0 : SpatialPoint → ℝ))
      (f := fun t : ℝ => (scale n)⁻¹ • Function.update z j t)
      (z j) ho (hu.const_smul (scale n)⁻¹)
  have hd := ht.mul hb
  unfold spatialCoordDeriv
  have hfun : (fun t : ℝ => cutoff n (Function.update z j t)) =
      (fun t : ℝ => Real.smoothTransition
        (scale n * Function.update z j t 2 - 1) *
          radialBump 0 ((scale n)⁻¹ • Function.update z j t)) := by
    funext t
    rw [cutoff, radialBump_scaled n]
  rw [hfun]
  have hh := hd.deriv
  simp only [Function.update_eq_self, map_smul, smul_eq_mul] at hh
  rw [← radialBump_scaled n z] at hh
  exact hh

theorem weighted_transition_derivative_bound (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B)
    (R y : ℝ) (hR : 0 < R) (hy : 0 ≤ y) :
    |deriv Real.smoothTransition (R * y - 1)| * (R * y) ≤ 2 * B := by
  by_cases hh : 1 < R * y - 1
  · rw [transition_deriv_zero_right _ hh, abs_zero, zero_mul]
    positivity
  · have ht : R * y ≤ 2 := by linarith
    exact (mul_le_mul_of_nonneg_right (hb _) (mul_nonneg hR.le hy)).trans
      (by nlinarith)

theorem coordinateVector_norm (j : Fin 3) : ‖spatialCoordinateVector j‖ = 1 := by
  simp [spatialCoordinateVector, Pi.norm_single]

theorem cutoff_derivative_height_bound
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B)
    (hd : ∀ q : SpatialPoint, ‖fderiv ℝ (radialBump 0) q‖ ≤ D)
    (n : ℕ) (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    |spatialCoordDeriv (cutoff n) z j * z 2| ≤ 2 * B + 2 * D := by
  change 0 < z 2 at hz
  have hR : 0 < scale n := scale_pos n
  have hi0 : 0 ≤ (scale n)⁻¹ * z 2 :=
    mul_nonneg (inv_nonneg.mpr hR.le) hz.le
  by_cases hr : ‖z‖ ≤ 2 * scale n
  · have hy : z 2 ≤ 2 * scale n := by
      have := norm_le_pi_norm z (2 : Fin 3)
      rw [Real.norm_eq_abs, abs_of_pos hz] at this
      exact this.trans hr
    have hv : |spatialCoordinateVector j 2| ≤ 1 := by
      have := norm_le_pi_norm (spatialCoordinateVector j) (2 : Fin 3)
      simpa only [Real.norm_eq_abs, coordinateVector_norm] using this
    have hf : |fderiv ℝ (radialBump 0) ((scale n)⁻¹ • z)
        (spatialCoordinateVector j)| ≤ D := by
      have hh := (fderiv ℝ (radialBump 0) ((scale n)⁻¹ • z)).le_opNorm
        (spatialCoordinateVector j)
      rw [coordinateVector_norm, mul_one] at hh
      simpa only [Real.norm_eq_abs] using hh.trans (hd _)
    have ht := weighted_transition_derivative_bound B hB hb (scale n) (z 2)
      (scale_pos n) hz.le
    have hi : (scale n)⁻¹ * z 2 ≤ 2 := by
      have h := (div_le_iff₀ (scale_pos n)).2 hy
      simpa only [div_eq_mul_inv, mul_comm] using h
    rw [cutoff_derivative_formula]
    calc
      |(deriv Real.smoothTransition (scale n * z 2 - 1) *
        (scale n * spatialCoordinateVector j 2) * radialBump n z +
        Real.smoothTransition (scale n * z 2 - 1) *
        ((scale n)⁻¹ * fderiv ℝ (radialBump 0) ((scale n)⁻¹ • z)
          (spatialCoordinateVector j))) * z 2|
          ≤ |deriv Real.smoothTransition (scale n * z 2 - 1)| * (scale n * z 2) +
            ((scale n)⁻¹ * z 2) * D := by
              rw [add_mul]
              refine (abs_add _ _).trans (add_le_add ?_ ?_)
              · simp only [abs_mul, abs_of_pos (scale_pos n), abs_of_pos hz,
                  abs_of_nonneg (radialBump n).nonneg]
                calc
                  _ = (|deriv Real.smoothTransition (scale n * z 2 - 1)| *
                      (scale n * z 2)) * (|spatialCoordinateVector j 2| *
                      radialBump n z) := by ring
                  _ ≤ (|deriv Real.smoothTransition (scale n * z 2 - 1)| *
                      (scale n * z 2)) * 1 :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_one₀ hv (radialBump n).nonneg (radialBump n).le_one)
                      (mul_nonneg (abs_nonneg _) (mul_nonneg hR.le hz.le))
                  _ = _ := mul_one _
              · simp only [abs_mul, abs_of_pos (inv_pos.mpr (scale_pos n)),
                  abs_of_pos hz, abs_of_nonneg (Real.smoothTransition.nonneg _)]
                calc
                  _ = (((scale n)⁻¹ * z 2) *
                      |fderiv ℝ (radialBump 0) ((scale n)⁻¹ • z)
                        (spatialCoordinateVector j)|) *
                      Real.smoothTransition (scale n * z 2 - 1) := by ring
                  _ ≤ (((scale n)⁻¹ * z 2) * D) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hf hi0)
                      (Real.smoothTransition.le_one _)
                      (Real.smoothTransition.nonneg _) (mul_nonneg hi0 hD)
                  _ = _ := mul_one _
      _ ≤ 2 * B + 2 * D := by nlinarith
  · have hs : z ∉ tsupport (cutoff n) := by
      intro h
      have hsub : tsupport (cutoff n) ⊆ tsupport (radialBump n) := tsupport_mul_subset_right
      have hm := hsub h
      rw [(radialBump n).tsupport_eq] at hm
      exact hr (by simpa only [mem_closedBall, dist_zero_right, radialBump] using hm)
    rw [congrFun (spatial_coord_eq_fderiv _ (cutoff_smooth n) j) z,
      fderiv_of_not_mem_tsupport ℝ hs]
    simp only [ContinuousLinearMap.zero_apply, zero_mul, abs_zero]
    positivity

end KerRealSeamA1A4743
