import CoreHardyWeightedIBP

/-! # Packet 025: the weighted square identity on the full volume

`∫ Σ_j (∂_jF)² = ∫ Σ_j (∂_jF - F W_j)² + ∫ ((1/4) F²/q₂² + (3/4) F²/S)`, and the split form with the two
weighted blocks as separate integrals.  Every block's integrability is supplied (continuous compactly supported
integrands, or a difference of them, or a nonnegative function dominated by an integrable one). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection}

section Integrability

theorem continuous_coreShell_mul_hardyWeight (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    Continuous (fun q : SpatialPoint => coreShell v R s q * hardyWeight j q) :=
  (coreShell_mul_hardyWeight_contDiff hv hR s j).continuous

theorem integrable_deriv_mul_weighted (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    Integrable (fun q => spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q))
      (volume : Measure SpatialPoint) := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  refine Continuous.integrable_of_hasCompactSupport
    ((continuous_spatialCoordDeriv (coreShell_contDiff hv hR s) j).mul
      (continuous_coreShell_mul_hardyWeight hv hR s j)) ?_
  exact (hasCompactSupport_spatialCoordDeriv (coreShell_contDiff hv hR s) (coreShell_hasCompactSupport R s) j).mul_right

theorem integrable_coreShell_mul_deriv_weighted (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    Integrable (fun q => coreShell v R s q
      * spatialCoordDeriv (fun w => coreShell v R s w * hardyWeight j w) q j) (volume : Measure SpatialPoint) := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  refine Continuous.integrable_of_hasCompactSupport
    ((coreShell_contDiff hv hR s).continuous.mul
      (continuous_spatialCoordDeriv (coreShell_mul_hardyWeight_contDiff hv hR s j) j)) ?_
  exact (coreShell_hasCompactSupport R s).mul_right

theorem integrable_deriv_sq (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    Integrable (fun q => spatialCoordDeriv (coreShell v R s) q j ^ 2) (volume : Measure SpatialPoint) := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  refine Continuous.integrable_of_hasCompactSupport
    ((continuous_spatialCoordDeriv (coreShell_contDiff hv hR s) j).pow 2) ?_
  have h := hasCompactSupport_spatialCoordDeriv (coreShell_contDiff hv hR s) (coreShell_hasCompactSupport R s) j
  exact h.comp_left (g := fun x : ℝ => x ^ 2) (by simp)

theorem integrable_weighted_sq (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    Integrable (fun q => (coreShell v R s q * hardyWeight j q) ^ 2) (volume : Measure SpatialPoint) := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  refine Continuous.integrable_of_hasCompactSupport ((continuous_coreShell_mul_hardyWeight hv hR s j).pow 2) ?_
  have h := coreShell_mul_hardyWeight_hasCompactSupport (v := v) R s j
  exact h.comp_left (g := fun x : ℝ => x ^ 2) (by simp)

theorem integrable_diff_sq (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    Integrable (fun q => (spatialCoordDeriv (coreShell v R s) q j - coreShell v R s q * hardyWeight j q) ^ 2)
      (volume : Measure SpatialPoint) := by
  have h2C : Integrable (fun q => 2 * (spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q)))
      (volume : Measure SpatialPoint) := (integrable_deriv_mul_weighted hv hR s j).const_mul 2
  have hAC : Integrable (fun q => spatialCoordDeriv (coreShell v R s) q j ^ 2
      - 2 * (spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q)))
      (volume : Measure SpatialPoint) := (integrable_deriv_sq hv hR s j).sub h2C
  have hACE : Integrable (fun q => spatialCoordDeriv (coreShell v R s) q j ^ 2
      - 2 * (spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q))
      + (coreShell v R s q * hardyWeight j q) ^ 2) (volume : Measure SpatialPoint) :=
    hAC.add (integrable_weighted_sq hv hR s j)
  exact hACE.congr (Filter.Eventually.of_forall (fun q => by beta_reduce; ring))

/-- `F² ∂_jW_j = F·∂_j(F W_j) - ∂_jF·(F W_j)` at every point (totalized product rule). -/
theorem coreShell_sq_mul_deriv_hardyWeight_eq (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) (q : SpatialPoint) :
    coreShell v R s q ^ 2 * spatialCoordDeriv (hardyWeight j) q j
      = coreShell v R s q * spatialCoordDeriv (fun w => coreShell v R s w * hardyWeight j w) q j
        - spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q) := by
  rw [coreShell_mul_spatialCoordDeriv_mul_hardyWeight hv hR s j q]; ring

theorem integrable_coreShell_sq_mul_deriv_hardyWeight (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    Integrable (fun q => coreShell v R s q ^ 2 * spatialCoordDeriv (hardyWeight j) q j)
      (volume : Measure SpatialPoint) :=
  ((integrable_coreShell_mul_deriv_weighted hv hR s j).sub (integrable_deriv_mul_weighted hv hR s j)).congr
    (Filter.Eventually.of_forall (fun q => (coreShell_sq_mul_deriv_hardyWeight_eq hv hR s j q).symm))

/-- **Two-times-cross-term identity**: `2 ∫ ∂_jF·(F W_j) + ∫ F² ∂_jW_j = 0`. -/
theorem two_mul_integral_deriv_mul_weighted_add (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    2 * ∫ q, spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q)
        ∂(volume : Measure SpatialPoint)
      + ∫ q, coreShell v R s q ^ 2 * spatialCoordDeriv (hardyWeight j) q j ∂(volume : Measure SpatialPoint) = 0 := by
  have h := coreShell_weighted_ibp hv hR s j
  have hsplit : ∫ q, coreShell v R s q * spatialCoordDeriv (fun w => coreShell v R s w * hardyWeight j w) q j
      ∂(volume : Measure SpatialPoint)
      = ∫ q, spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q)
          ∂(volume : Measure SpatialPoint)
        + ∫ q, coreShell v R s q ^ 2 * spatialCoordDeriv (hardyWeight j) q j ∂(volume : Measure SpatialPoint) := by
    rw [← integral_add (integrable_deriv_mul_weighted hv hR s j) (integrable_coreShell_sq_mul_deriv_hardyWeight hv hR s j)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun q => by
      beta_reduce; rw [coreShell_sq_mul_deriv_hardyWeight_eq hv hR s j q]; ring))
  rw [hsplit] at h
  linarith

end Integrability

/-- `F² (div W + |W|²) = -((1/4) F²/q₂² + (3/4) F²/S)` at every point. -/
theorem coreShell_sq_mul_div_add_sq (R : ℝ) (s : Slot) (q : SpatialPoint) :
    ∑ j : Fin 3, coreShell v R s q ^ 2 * spatialCoordDeriv (hardyWeight j) q j
      + ∑ j : Fin 3, (coreShell v R s q * hardyWeight j q) ^ 2
      = -((1 / 4) * (coreShell v R s q ^ 2 / q 2 ^ 2) + (3 / 4) * (coreShell v R s q ^ 2 / sumSq q)) := by
  by_cases hq : 0 < q 2
  · have h := hardyWeight_div_add_sq hq
    rw [← Finset.mul_sum]
    have e : ∑ j : Fin 3, (coreShell v R s q * hardyWeight j q) ^ 2
        = coreShell v R s q ^ 2 * ∑ j : Fin 3, hardyWeight j q ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, ← mul_add, h]
    ring
  · rw [coreShell_eq_zero_of_not_pos hq]; simp

/-- **The weighted square identity** (combined weighted block). -/
theorem coreShell_weighted_identity_combined (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ∫ q, ∑ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j ^ 2 ∂(volume : Measure SpatialPoint)
      = ∫ q, ∑ j : Fin 3, (spatialCoordDeriv (coreShell v R s) q j - coreShell v R s q * hardyWeight j q) ^ 2
          ∂(volume : Measure SpatialPoint)
        + ∫ q, ((1 / 4) * (coreShell v R s q ^ 2 / q 2 ^ 2) + (3 / 4) * (coreShell v R s q ^ 2 / sumSq q))
          ∂(volume : Measure SpatialPoint) := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  set F := coreShell v R s with hF
  -- integrable pieces
  have hA : Integrable (fun q => ∑ j : Fin 3, spatialCoordDeriv F q j ^ 2) volume :=
    integrable_finset_sum _ (fun j _ => integrable_deriv_sq hv hR s j)
  have hC : Integrable (fun q => ∑ j : Fin 3, spatialCoordDeriv F q j * (F q * hardyWeight j q)) volume :=
    integrable_finset_sum _ (fun j _ => integrable_deriv_mul_weighted hv hR s j)
  have hD : Integrable (fun q => ∑ j : Fin 3, F q ^ 2 * spatialCoordDeriv (hardyWeight j) q j) volume :=
    integrable_finset_sum _ (fun j _ => integrable_coreShell_sq_mul_deriv_hardyWeight hv hR s j)
  have hE : Integrable (fun q => ∑ j : Fin 3, (F q * hardyWeight j q) ^ 2) volume :=
    integrable_finset_sum _ (fun j _ => integrable_weighted_sq hv hR s j)
  -- pointwise expansion of the square
  have hpt : (fun q => ∑ j : Fin 3, (spatialCoordDeriv F q j - F q * hardyWeight j q) ^ 2)
      = fun q => (∑ j : Fin 3, spatialCoordDeriv F q j ^ 2 - 2 * ∑ j : Fin 3, spatialCoordDeriv F q j * (F q * hardyWeight j q))
          + ∑ j : Fin 3, (F q * hardyWeight j q) ^ 2 := by
    funext q; simp only [Fin.sum_univ_three]; ring
  -- the combined weighted block is minus (D + E)
  have hG : (fun q => ((1 / 4) * (F q ^ 2 / q 2 ^ 2) + (3 / 4) * (F q ^ 2 / sumSq q)))
      = fun q => -((∑ j : Fin 3, F q ^ 2 * spatialCoordDeriv (hardyWeight j) q j)
          + ∑ j : Fin 3, (F q * hardyWeight j q) ^ 2) := by
    funext q; rw [coreShell_sq_mul_div_add_sq R s q]; ring
  -- cross terms
  have hcross : 2 * ∫ q, ∑ j : Fin 3, spatialCoordDeriv F q j * (F q * hardyWeight j q) ∂volume
      + ∫ q, ∑ j : Fin 3, F q ^ 2 * spatialCoordDeriv (hardyWeight j) q j ∂volume = 0 := by
    rw [integral_finset_sum _ (fun j _ => integrable_deriv_mul_weighted hv hR s j),
      integral_finset_sum _ (fun j _ => integrable_coreShell_sq_mul_deriv_hardyWeight hv hR s j),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun j _ => two_mul_integral_deriv_mul_weighted_add hv hR s j)
  have h2C : Integrable (fun q => 2 * ∑ j : Fin 3, spatialCoordDeriv F q j * (F q * hardyWeight j q)) volume :=
    hC.const_mul 2
  have hAC : Integrable (fun q => ∑ j : Fin 3, spatialCoordDeriv F q j ^ 2
      - 2 * ∑ j : Fin 3, spatialCoordDeriv F q j * (F q * hardyWeight j q)) volume := hA.sub h2C
  have hDE : Integrable (fun q => (∑ j : Fin 3, F q ^ 2 * spatialCoordDeriv (hardyWeight j) q j)
      + ∑ j : Fin 3, (F q * hardyWeight j q) ^ 2) volume := hD.add hE
  rw [hpt, hG, integral_add hAC hE, integral_sub hA h2C, integral_mul_left, integral_neg, integral_add hD hE]
  linarith

/-- The `(1/4)`-block and the `(3/4)`-block are integrable: nonnegative and dominated by the integrable combined block. -/
theorem integrable_combined_block (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    Integrable (fun q => ((1 / 4) * (coreShell v R s q ^ 2 / q 2 ^ 2) + (3 / 4) * (coreShell v R s q ^ 2 / sumSq q)))
      (volume : Measure SpatialPoint) := by
  have hD : Integrable (fun q => ∑ j : Fin 3, coreShell v R s q ^ 2 * spatialCoordDeriv (hardyWeight j) q j) volume :=
    integrable_finset_sum _ (fun j _ => integrable_coreShell_sq_mul_deriv_hardyWeight hv hR s j)
  have hE : Integrable (fun q => ∑ j : Fin 3, (coreShell v R s q * hardyWeight j q) ^ 2) volume :=
    integrable_finset_sum _ (fun j _ => integrable_weighted_sq hv hR s j)
  refine ((hD.add hE).neg).congr (Filter.Eventually.of_forall (fun q => ?_))
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [coreShell_sq_mul_div_add_sq R s q]; ring

end KWReverseCore

#print axioms KWReverseCore.two_mul_integral_deriv_mul_weighted_add
#print axioms KWReverseCore.coreShell_weighted_identity_combined
#print axioms KWReverseCore.integrable_combined_block
