import CoreHardySupport

/-! # Packet 025 (Helper B): weighted transport of the core shell to the angular carrier

`(coreShell)^2 / |q|^2` is exactly the square of the accepted derivative lift `liftD η₀` of the core profile, and
`(coreShell)^2 / q₂^2` is the square of `liftD η₀` of the profile divided by the height; both transport through the
accepted review-007 Cartesian derivative identity with the constant `cD η₀`. -/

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

/-- Pointwise: the radius-weighted square of the core shell is the square of the derivative lift. -/
theorem coreShell_sq_div_sumSq {v : SliceCorrection} (R : ℝ) (s : Slot) (q : SpatialPoint) :
    (coreShell v R s q) ^ 2 / (∑ i : Fin 3, (q i) ^ 2)
      = (liftD η₀ (coreProfile v R s) q) ^ 2 := by
  rw [coreShell_def, liftV_apply, liftD_apply]
  by_cases hq : q ∈ spatialH
  · rw [dif_pos hq, dif_pos hq]
    have hr : 0 < rad q := rad_pos_of_height ((mem_spatialH_iff q).mp hq)
    have hS : rad q ^ 2 = ∑ i : Fin 3, (q i) ^ 2 :=
      rad_sq q (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [← hS]
    field_simp
  · rw [dif_neg hq, dif_neg hq]
    simp

/-- Pointwise: the height-weighted square of the core shell is the square of the derivative lift of the
height-divided profile. -/
theorem coreShell_sq_div_height_sq {v : SliceCorrection} (R : ℝ) (s : Slot) (q : SpatialPoint) :
    (coreShell v R s q) ^ 2 / (q 2) ^ 2
      = (liftD η₀ (fun u : sphere (0 : E3) 1 => coreProfile v R s u / (u : E3) 2) q) ^ 2 := by
  rw [coreShell_def, liftV_apply, liftD_apply]
  by_cases hq : q ∈ spatialH
  · rw [dif_pos hq, dif_pos hq]
    have hq2 : 0 < q 2 := (mem_spatialH_iff q).mp hq
    have hr : 0 < rad q := rad_pos_of_height hq2
    rw [dirOf_apply q hq2 2]
    field_simp
    ring
  · rw [dif_neg hq, dif_neg hq]
    simp

theorem coreShell_radius_sq_integral {v : SliceCorrection} (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ∫ q, (coreShell v R s q) ^ 2 / (∑ i : Fin 3, (q i) ^ 2) ∂(volume : Measure SpatialPoint)
      = KWAngularShellLift.cD η₀ * ∫ u : sphere (0 : E3) 1, (coreProfile v R s u) ^ 2 ∂σplus := by
  have _ := hR
  have hφ : Measurable (coreProfile v R s) := coreProfile_measurable hv R s
  have hη : Measurable η₀ := η₀_admissible.measurable
  have hD : Measurable (liftD η₀ (coreProfile v R s)) := liftD_measurable hη hφ
  simp_rw [coreShell_sq_div_sumSq]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => sq_nonneg _)
      (hD.pow_const 2).aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => sq_nonneg _)
      (hφ.pow_const 2).aestronglyMeasurable]
  have h1 : ∫⁻ q, ENNReal.ofReal (liftD η₀ (coreProfile v R s) q ^ 2) ∂(volume : Measure SpatialPoint)
      = ∫⁻ q, ENNReal.ofReal (liftD η₀ (coreProfile v R s) q ^ 2) ∂KWA3SliceMeasure.spatialMeasure :=
    lintegral_liftGen_sq (fun r => η₀ r / r) (coreProfile v R s)
  rw [h1, lintegral_liftD_sq hη hφ, ENNReal.toReal_mul, cD]

theorem coreShell_height_sq_integral {v : SliceCorrection} (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ∫ q, (coreShell v R s q) ^ 2 / (q 2) ^ 2 ∂(volume : Measure SpatialPoint)
      = KWAngularShellLift.cD η₀ * ∫ u : sphere (0 : E3) 1, (coreProfile v R s u / (u : E3) 2) ^ 2 ∂σplus := by
  have _ := hR
  have hh : Measurable (fun u : sphere (0 : E3) 1 => (u : E3) 2) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).measurable
  have hφ : Measurable (fun u : sphere (0 : E3) 1 => coreProfile v R s u / (u : E3) 2) :=
    (coreProfile_measurable hv R s).div hh
  have hη : Measurable η₀ := η₀_admissible.measurable
  have hD : Measurable (liftD η₀ (fun u : sphere (0 : E3) 1 => coreProfile v R s u / (u : E3) 2)) :=
    liftD_measurable hη hφ
  simp_rw [coreShell_sq_div_height_sq]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => sq_nonneg _)
      (hD.pow_const 2).aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => sq_nonneg _)
      (hφ.pow_const 2).aestronglyMeasurable]
  have h1 : ∫⁻ q, ENNReal.ofReal (liftD η₀ (fun u : sphere (0 : E3) 1 => coreProfile v R s u / (u : E3) 2) q ^ 2)
        ∂(volume : Measure SpatialPoint)
      = ∫⁻ q, ENNReal.ofReal (liftD η₀ (fun u : sphere (0 : E3) 1 => coreProfile v R s u / (u : E3) 2) q ^ 2)
        ∂KWA3SliceMeasure.spatialMeasure :=
    lintegral_liftGen_sq (fun r => η₀ r / r) _
  rw [h1, lintegral_liftD_sq hη hφ, ENNReal.toReal_mul, cD]

end KWReverseCore

#print axioms KWReverseCore.coreShell_radius_sq_integral
#print axioms KWReverseCore.coreShell_height_sq_integral
