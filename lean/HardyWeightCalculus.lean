import HardyWeightInterface

/-! # Packet 025: calculus of the rational Hardy weight on the open half-space

Coordinate slice derivatives of `hardyWeight j` (the actual `spatialCoordDeriv`, a one-variable `deriv` of the
slice `t ↦ W_j (update q j t)`), the divergence identity `Σ_j ∂_j W_j = -1/(2 q₂²) - 1/(2 S)` and the
combination `div W + |W|² = -1/(4 q₂²) - 3/(4 S)`, all on `0 < q 2`.  Only rational functions are differentiated;
no square root appears. -/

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

/-- `S(update q j t) = t² + (S q - q j²)`. -/
theorem sumSq_update (q : SpatialPoint) (j : Fin 3) (t : ℝ) :
    sumSq (Function.update q j t) = t ^ 2 + (sumSq q - q j ^ 2) := by
  simp only [sumSq_apply]
  fin_cases j <;> simp <;> ring

/-- `d/dt [t / (2 (t² + c))] = (c - t²) / (2 (t² + c)²)`. -/
theorem hasDerivAt_ratio (c t : ℝ) (h : t ^ 2 + c ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (2 * (t ^ 2 + c))) ((c - t ^ 2) / (2 * (t ^ 2 + c) ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * (t ^ 2 + c)) (2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) t :=
    ((hasDerivAt_pow 2 t).add_const c).const_mul 2
  have h2 := (hasDerivAt_id' t).div h1 (mul_ne_zero two_ne_zero h)
  convert h2 using 1
  push_cast
  field_simp
  ring

/-- `d/dt [1 / (2 t)] = -(1 / (2 t²))`. -/
theorem hasDerivAt_half_inv (t : ℝ) (h : t ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-(1 / (2 * t ^ 2))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
  have h2 := (hasDerivAt_const t (1 : ℝ)).div h1 (mul_ne_zero two_ne_zero h)
  convert h2 using 1
  field_simp
  ring

theorem hardyWeight_update_zero (q : SpatialPoint) (t : ℝ) :
    hardyWeight 0 (Function.update q 0 t) = -(t / (2 * (t ^ 2 + (sumSq q - q 0 ^ 2)))) := by
  rw [hardyWeight_zero, sumSq_update, Function.update_self]

theorem hardyWeight_update_one (q : SpatialPoint) (t : ℝ) :
    hardyWeight 1 (Function.update q 1 t) = -(t / (2 * (t ^ 2 + (sumSq q - q 1 ^ 2)))) := by
  rw [hardyWeight_one, sumSq_update, Function.update_self]

theorem hardyWeight_update_two (q : SpatialPoint) (t : ℝ) :
    hardyWeight 2 (Function.update q 2 t) = 1 / (2 * t) - t / (2 * (t ^ 2 + (sumSq q - q 2 ^ 2))) := by
  rw [hardyWeight_two, sumSq_update, Function.update_self]

theorem sq_add_sub_ne_zero {q : SpatialPoint} (hq : 0 < q 2) (j : Fin 3) :
    q j ^ 2 + (sumSq q - q j ^ 2) ≠ 0 := by
  rw [show q j ^ 2 + (sumSq q - q j ^ 2) = sumSq q by ring]
  exact (sumSq_pos_of_height hq).ne'

theorem hasDerivAt_hardyWeight_slice_zero (q : SpatialPoint) (hq : 0 < q 2) :
    HasDerivAt (fun t => hardyWeight 0 (Function.update q 0 t))
      (-(((sumSq q - q 0 ^ 2) - q 0 ^ 2) / (2 * (q 0 ^ 2 + (sumSq q - q 0 ^ 2)) ^ 2))) (q 0) := by
  have hfun : (fun t => hardyWeight 0 (Function.update q 0 t))
      = fun t => -(t / (2 * (t ^ 2 + (sumSq q - q 0 ^ 2)))) := funext (fun t => hardyWeight_update_zero q t)
  rw [hfun]
  exact (hasDerivAt_ratio (sumSq q - q 0 ^ 2) (q 0) (sq_add_sub_ne_zero hq 0)).neg

theorem hasDerivAt_hardyWeight_slice_one (q : SpatialPoint) (hq : 0 < q 2) :
    HasDerivAt (fun t => hardyWeight 1 (Function.update q 1 t))
      (-(((sumSq q - q 1 ^ 2) - q 1 ^ 2) / (2 * (q 1 ^ 2 + (sumSq q - q 1 ^ 2)) ^ 2))) (q 1) := by
  have hfun : (fun t => hardyWeight 1 (Function.update q 1 t))
      = fun t => -(t / (2 * (t ^ 2 + (sumSq q - q 1 ^ 2)))) := funext (fun t => hardyWeight_update_one q t)
  rw [hfun]
  exact (hasDerivAt_ratio (sumSq q - q 1 ^ 2) (q 1) (sq_add_sub_ne_zero hq 1)).neg

theorem hasDerivAt_hardyWeight_slice_two (q : SpatialPoint) (hq : 0 < q 2) :
    HasDerivAt (fun t => hardyWeight 2 (Function.update q 2 t))
      (-(1 / (2 * q 2 ^ 2)) - ((sumSq q - q 2 ^ 2) - q 2 ^ 2) / (2 * (q 2 ^ 2 + (sumSq q - q 2 ^ 2)) ^ 2)) (q 2) := by
  have hfun : (fun t => hardyWeight 2 (Function.update q 2 t))
      = fun t => 1 / (2 * t) - t / (2 * (t ^ 2 + (sumSq q - q 2 ^ 2))) := funext (fun t => hardyWeight_update_two q t)
  rw [hfun]
  exact (hasDerivAt_half_inv (q 2) hq.ne').sub (hasDerivAt_ratio (sumSq q - q 2 ^ 2) (q 2) (sq_add_sub_ne_zero hq 2))

/-- Each slice of `W_j` is differentiable at `q j` on the open half-space, with derivative the actual
`spatialCoordDeriv`. -/
theorem hasDerivAt_hardyWeight_slice (q : SpatialPoint) (hq : 0 < q 2) (j : Fin 3) :
    HasDerivAt (fun t => hardyWeight j (Function.update q j t)) (spatialCoordDeriv (hardyWeight j) q j) (q j) := by
  unfold spatialCoordDeriv
  fin_cases j
  · exact (hasDerivAt_hardyWeight_slice_zero q hq).differentiableAt.hasDerivAt
  · exact (hasDerivAt_hardyWeight_slice_one q hq).differentiableAt.hasDerivAt
  · exact (hasDerivAt_hardyWeight_slice_two q hq).differentiableAt.hasDerivAt

/-- **Divergence of the weight**: `Σ_j ∂_j W_j = -1/(2 q₂²) - 1/(2 S)` on `0 < q 2`. -/
theorem sum_spatialCoordDeriv_hardyWeight {q : SpatialPoint} (hq : 0 < q 2) :
    ∑ j : Fin 3, spatialCoordDeriv (hardyWeight j) q j = -(1 / (2 * q 2 ^ 2)) - 1 / (2 * sumSq q) := by
  have hS := sumSq_pos_of_height hq
  rw [Fin.sum_univ_three]
  unfold spatialCoordDeriv
  rw [(hasDerivAt_hardyWeight_slice_zero q hq).deriv, (hasDerivAt_hardyWeight_slice_one q hq).deriv,
    (hasDerivAt_hardyWeight_slice_two q hq).deriv]
  have e0 : q 0 ^ 2 + (sumSq q - q 0 ^ 2) = sumSq q := by ring
  have e1 : q 1 ^ 2 + (sumSq q - q 1 ^ 2) = sumSq q := by ring
  have e2 : q 2 ^ 2 + (sumSq q - q 2 ^ 2) = sumSq q := by ring
  rw [e0, e1, e2]
  rw [sumSq_apply] at hS ⊢
  have hS' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≠ 0 := hS.ne'
  have hc : q 2 ≠ 0 := hq.ne'
  field_simp
  ring

/-- **The weight combination**: `div W + |W|² = -1/(4 q₂²) - 3/(4 S)` on `0 < q 2`. -/
theorem hardyWeight_div_add_sq {q : SpatialPoint} (hq : 0 < q 2) :
    ∑ j : Fin 3, spatialCoordDeriv (hardyWeight j) q j + ∑ j : Fin 3, hardyWeight j q ^ 2
      = -(1 / (4 * q 2 ^ 2)) - 3 / (4 * sumSq q) := by
  rw [sum_spatialCoordDeriv_hardyWeight hq, sum_hardyWeight_sq hq]
  have hS' : sumSq q ≠ 0 := (sumSq_pos_of_height hq).ne'
  have hc : q 2 ≠ 0 := hq.ne'
  field_simp
  ring

end KWReverseCore

#print axioms KWReverseCore.hasDerivAt_hardyWeight_slice
#print axioms KWReverseCore.sum_spatialCoordDeriv_hardyWeight
#print axioms KWReverseCore.hardyWeight_div_add_sq
