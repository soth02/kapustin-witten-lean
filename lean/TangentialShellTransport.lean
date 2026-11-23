import CoreHardyWeightedSplit

/-! # Packet 026 (Helper A): transport of the tangential slot lift to the angular carrier

The frozen auxiliary object `tangentialLift v R s j = liftD η₀ (fun u => derivPart (angularOutput v R u) j s)`
carries the shell divisor `1/‖q‖`, so its square transports to the hemisphere with the **derivative** radial
constant `cD η₀` (never `cV`).  Integrability of the square is obtained from the finite `ℝ≥0∞` identity
(`lintegral_liftD_sq` + `cDE_lt_top`) together with the accepted review-023 slot integrability on `σplus`. -/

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

/-! ## 1. The frozen auxiliary object -/

/-- **The frozen tangential lift.**  The `1/ρ`-divisor derivative lift of the scalar slot-`s`,
direction-`j` tangential block of the actual angular output. -/
noncomputable def tangentialLift (v : SliceCorrection) (R : ℝ) (s : Slot) (j : Fin 3) :
    SpatialPoint → ℝ :=
  liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s)

theorem tangentialLift_def (v : SliceCorrection) (R : ℝ) (s : Slot) (j : Fin 3) :
    tangentialLift v R s j
      = liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) := rfl

/-! ## 2. Measurability and the scalar slot bound on the hemisphere -/

/-- The scalar slot block is measurable in the direction (review-001 `angularOutput_measurable_dir`
composed with the coordinate evaluation; `derivPart_apply` is definitional). -/
theorem measurable_derivPart_slot {v : SliceCorrection} (hv : SliceCore v) (R : ℝ) (s : Slot)
    (j : Fin 3) :
    Measurable (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) := by
  simp only [derivPart_apply]
  exact (continuous_apply (Sum.inl (s, j))).measurable.comp (angularOutput_measurable_dir hv R)

/-- A single slot square is dominated by the fibre square of the same derivative block. -/
theorem derivPart_slot_sq_le (y : AngularValue) (j : Fin 3) (s : Slot) :
    (derivPart y j s) ^ 2 ≤ ‖derivPart y j‖ ^ 2 := by
  have hnorm : ‖derivPart y j‖ ^ 2 = ∑ t : Slot, (derivPart y j t) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact Finset.single_le_sum (fun t _ => sq_nonneg (derivPart y j t)) (Finset.mem_univ s)

/-- Hemisphere integrability of the scalar slot square (from review-023 `integrable_derivPart_sq`). -/
theorem integrable_derivPart_slot_sq {v : SliceCorrection} (hv : SliceCore v) {R : ℝ} (hR : 0 < R)
    (s : Slot) (j : Fin 3) :
    Integrable (fun u : sphere (0 : E3) 1 => (derivPart (angularOutput v R u) j s) ^ 2) σplus := by
  refine (integrable_derivPart_sq hv hR j).mono' ?_ ?_
  · exact ((measurable_derivPart_slot hv R s j).pow_const 2).aestronglyMeasurable
  · refine ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact derivPart_slot_sq_le _ j s

/-! ## 3. The `ℝ≥0∞` transfer -/

/-- The Lebesgue transfer of the squared tangential lift: full volume → `spatialMeasure` → hemisphere,
with the derivative radial constant `cDE η₀`. -/
theorem lintegral_tangentialLift_sq {v : SliceCorrection} (hv : SliceCore v) {R : ℝ} (hR : 0 < R)
    (s : Slot) (j : Fin 3) :
    ∫⁻ q, ENNReal.ofReal (tangentialLift v R s j q ^ 2) ∂(volume : Measure SpatialPoint)
      = KWAngularShellLift.cDE η₀ * ∫⁻ u : sphere (0 : E3) 1,
          ENNReal.ofReal ((derivPart (angularOutput v R u) j s) ^ 2) ∂σplus := by
  have _ := hR
  have hη : Measurable η₀ := η₀_admissible.measurable
  have hφ : Measurable (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) :=
    measurable_derivPart_slot hv R s j
  simp only [tangentialLift_def]
  have h1 : ∫⁻ q, ENNReal.ofReal (liftD η₀
        (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q ^ 2)
        ∂(volume : Measure SpatialPoint)
      = ∫⁻ q, ENNReal.ofReal (liftD η₀
        (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q ^ 2)
        ∂KWA3SliceMeasure.spatialMeasure :=
    lintegral_liftGen_sq (fun r => η₀ r / r) _
  rw [h1, lintegral_liftD_sq hη hφ]

/-! ## 4. The four deliverables -/

theorem integrable_tangentialLift_sq {v : SliceCorrection} (hv : SliceCore v) {R : ℝ} (hR : 0 < R)
    (s : Slot) (j : Fin 3) :
    Integrable (fun q : SpatialPoint => tangentialLift v R s j q ^ 2)
      (volume : Measure SpatialPoint) := by
  have hη : Measurable η₀ := η₀_admissible.measurable
  have hφ : Measurable (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) :=
    measurable_derivPart_slot hv R s j
  have hD : Measurable (tangentialLift v R s j) := liftD_measurable hη hφ
  have hsph : ∫⁻ u : sphere (0 : E3) 1,
      ENNReal.ofReal ((derivPart (angularOutput v R u) j s) ^ 2) ∂σplus ≠ ∞ := by
    have hfin := (integrable_derivPart_slot_sq hv hR s j).2
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => sq_nonneg _)] at hfin
    exact hfin.ne
  refine ⟨(hD.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => sq_nonneg _),
    lintegral_tangentialLift_sq hv hR s j]
  exact lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (KWAngularShellLift.cDE_lt_top η₀_admissible).ne hsph)

theorem integral_tangentialLift_sq {v : SliceCorrection} (hv : SliceCore v) {R : ℝ} (hR : 0 < R)
    (s : Slot) (j : Fin 3) :
    ∫ q, tangentialLift v R s j q ^ 2 ∂(volume : Measure SpatialPoint)
      = KWAngularShellLift.cD η₀ * ∫ u : sphere (0 : E3) 1,
          (derivPart (angularOutput v R u) j s) ^ 2 ∂σplus := by
  have hη : Measurable η₀ := η₀_admissible.measurable
  have hφ : Measurable (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) :=
    measurable_derivPart_slot hv R s j
  have hD : Measurable (tangentialLift v R s j) := liftD_measurable hη hφ
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => sq_nonneg _)
      (hD.pow_const 2).aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => sq_nonneg _)
      (hφ.pow_const 2).aestronglyMeasurable]
  rw [lintegral_tangentialLift_sq hv hR s j, ENNReal.toReal_mul, cD]

theorem integrable_tangentialLift_sq_sum {v : SliceCorrection} (hv : SliceCore v) {R : ℝ}
    (hR : 0 < R) (s : Slot) :
    Integrable (fun q : SpatialPoint => ∑ j : Fin 3, tangentialLift v R s j q ^ 2)
      (volume : Measure SpatialPoint) :=
  integrable_finset_sum _ fun j _ => integrable_tangentialLift_sq hv hR s j

theorem integral_tangentialLift_sq_sum {v : SliceCorrection} (hv : SliceCore v) {R : ℝ}
    (hR : 0 < R) (s : Slot) :
    ∫ q, ∑ j : Fin 3, tangentialLift v R s j q ^ 2 ∂(volume : Measure SpatialPoint)
      = KWAngularShellLift.cD η₀ * ∫ u : sphere (0 : E3) 1,
          ∑ j : Fin 3, (derivPart (angularOutput v R u) j s) ^ 2 ∂σplus := by
  rw [integral_finset_sum _ (fun j _ => integrable_tangentialLift_sq hv hR s j),
    integral_finset_sum _ (fun j _ => integrable_derivPart_slot_sq hv hR s j),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => integral_tangentialLift_sq hv hR s j

end KWReverseCore

#print axioms KWReverseCore.integrable_tangentialLift_sq
#print axioms KWReverseCore.integral_tangentialLift_sq
#print axioms KWReverseCore.integrable_tangentialLift_sq_sum
#print axioms KWReverseCore.integral_tangentialLift_sq_sum
