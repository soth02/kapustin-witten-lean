import TangentialShellCancellation
import TangentialShellTransport

/-! # Packet 026 (parent): the per-slot angular Hardy inequality

Combines the accepted review-025 weighted identity (transported to the hemisphere with the constant
`cD η₀`) with the packet-026 pointwise cancellation and Helper A's derivative-lift transfer.

The squares are dropped **only after** the cancellation, and every integral subtraction is justified
by integrability first (review-025 `integrable_deriv_sq`, `integrable_diff_sq`; Helper A's
`integrable_tangentialLift_sq_sum`).  `(G - H)^2` is never integrated: it is discarded by pointwise
nonnegativity inside `integral_mono`, which needs integrability only of the two sides it compares. -/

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

/-- **Per-slot angular Hardy inequality.**  For every actual core `v`, every sampling radius `R > 0`
and every slot `s`, the quarter-weighted height energy plus three quarters of the value energy of the
slot profile is dominated by the slot's tangential derivative energy.  The constant `cD η₀` cancels
exactly; it is the same fixed positive constant on both sides. -/
theorem hardy_slot_inequality (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    (1 / 4) * ∫ u : sphere (0 : E3) 1, (coreProfile v R s u / (u : E3) 2) ^ 2 ∂σplus
        + (3 / 4) * ∫ u : sphere (0 : E3) 1, (coreProfile v R s u) ^ 2 ∂σplus
      ≤ ∫ u : sphere (0 : E3) 1, ∑ j : Fin 3, (derivPart (angularOutput v R u) j s) ^ 2 ∂σplus := by
  have hD : Integrable
      (fun q : SpatialPoint => ∑ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j ^ 2)
      (volume : Measure SpatialPoint) :=
    integrable_finset_sum _ (fun j _ => integrable_deriv_sq hv hR s j)
  have hDiff : Integrable
      (fun q : SpatialPoint => ∑ j : Fin 3,
        (spatialCoordDeriv (coreShell v R s) q j - coreShell v R s q * hardyWeight j q) ^ 2)
      (volume : Measure SpatialPoint) :=
    integrable_finset_sum _ (fun j _ => integrable_diff_sq hv hR s j)
  have hG := integrable_tangentialLift_sq_sum hv hR s
  have htrans := coreShell_weighted_identity_transported hv hR s
  have hsub := integral_sub hD hDiff
  have hle : ∀ q : SpatialPoint,
      (∑ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j ^ 2)
          - ∑ j : Fin 3,
              (spatialCoordDeriv (coreShell v R s) q j - coreShell v R s q * hardyWeight j q) ^ 2
        ≤ ∑ j : Fin 3, tangentialLift v R s j q ^ 2 := by
    intro q
    have hc := tangential_cancellation (v := v) (R := R) hv s q
    have hnn : (0 : ℝ) ≤ ∑ j : Fin 3,
        (liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q
          - coreShell v R s q * hardyWeight j q) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    simp only [tangentialLift_def]
    linarith
  have hmono := integral_mono (hD.sub hDiff) hG hle
  simp only [Pi.sub_apply] at hmono
  have hcD : 0 < KWAngularShellLift.cD η₀ := KWAngularShellLift.cD_η₀_pos
  refine le_of_mul_le_mul_left ?_ hcD
  rw [← integral_tangentialLift_sq_sum hv hR s]
  linarith

/-- Dropping the (nonnegative) value block from the per-slot inequality. -/
theorem hardy_slot_height_inequality (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    (1 / 4) * ∫ u : sphere (0 : E3) 1, (coreProfile v R s u / (u : E3) 2) ^ 2 ∂σplus
      ≤ ∫ u : sphere (0 : E3) 1, ∑ j : Fin 3, (derivPart (angularOutput v R u) j s) ^ 2 ∂σplus := by
  have h := hardy_slot_inequality hv hR s
  have hY : (0 : ℝ) ≤ ∫ u : sphere (0 : E3) 1, (coreProfile v R s u) ^ 2 ∂σplus :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

/-- A single value slot is dominated by the fibre norm. -/
theorem valueOutput_slot_sq_le (v : SliceCorrection) (R : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    (valueOutput v R u s) ^ 2 ≤ ‖valueOutput v R u‖ ^ 2 := by
  have hn : ‖valueOutput v R u‖ ^ 2 = ∑ t : Slot, (valueOutput v R u t) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun t _ => by rw [Real.norm_eq_abs, sq_abs])
  rw [hn]
  exact Finset.single_le_sum (f := fun t : Slot => (valueOutput v R u t) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ s)

/-- The height-weighted slot profile is integrable on the hemisphere (dominated by the accepted
Hardy block of review-023). -/
theorem integrable_coreProfile_div_height_sq (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    Integrable (fun u : sphere (0 : E3) 1 => (coreProfile v R s u / (u : E3) 2) ^ 2) σplus := by
  have hh : Measurable (fun u : sphere (0 : E3) 1 => (u : E3) 2) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).measurable
  have hmeas : AEStronglyMeasurable
      (fun u : sphere (0 : E3) 1 => (coreProfile v R s u / (u : E3) 2) ^ 2) σplus :=
    (((coreProfile_measurable hv R s).div hh).pow_const 2).aestronglyMeasurable
  refine (integrable_hardyPart_sq hv hR).mono' hmeas (Filter.Eventually.of_forall (fun u => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hardyPart_norm_sq_core, div_pow,
    div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (valueOutput_slot_sq_le v R u s)
    (inv_nonneg.2 (sq_nonneg _))

/-- **`HardyBound 4` on every actual core field.**  The constant `4` does not depend on `v`, on its
vanishing collar, or on the sampling radius `r > 0`. -/
theorem hardyBound_four : HardyBound 4 := by
  intro v hv r hr
  have hsum : ∑ s : Slot, (1 / 4) * ∫ u : sphere (0 : E3) 1,
        (coreProfile v r s u / (u : E3) 2) ^ 2 ∂σplus
      ≤ ∑ s : Slot, ∫ u : sphere (0 : E3) 1,
        ∑ j : Fin 3, (derivPart (angularOutput v r u) j s) ^ 2 ∂σplus :=
    Finset.sum_le_sum (fun s _ => hardy_slot_height_inequality hv hr s)
  have hL : ∑ s : Slot, ∫ u : sphere (0 : E3) 1,
        (coreProfile v r s u / (u : E3) 2) ^ 2 ∂σplus = Ehardy v r := by
    rw [← integral_finset_sum _ (fun s _ => integrable_coreProfile_div_height_sq hv hr s), Ehardy_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    beta_reduce
    have hn : ‖valueOutput v r u‖ ^ 2 = ∑ t : Slot, (valueOutput v r u t) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl (fun t _ => by rw [Real.norm_eq_abs, sq_abs])
    rw [hn, Finset.sum_div]
    exact Finset.sum_congr rfl (fun t _ => by rw [div_pow]; rfl)
  have hRhs : ∑ s : Slot, ∫ u : sphere (0 : E3) 1,
        ∑ j : Fin 3, (derivPart (angularOutput v r u) j s) ^ 2 ∂σplus = Egrad v r := by
    rw [← integral_finset_sum _ (fun s _ =>
      integrable_finset_sum _ (fun j _ => integrable_derivPart_slot_sq hv hr s j)), Egrad]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_congr rfl (fun t _ => by rw [Real.norm_eq_abs, sq_abs])).symm
  rw [← Finset.mul_sum, hL] at hsum
  rw [hRhs] at hsum
  linarith

end KWReverseCore

#print axioms KWReverseCore.hardy_slot_inequality
#print axioms KWReverseCore.hardy_slot_height_inequality
#print axioms KWReverseCore.integrable_coreProfile_div_height_sq
#print axioms KWReverseCore.hardyBound_four
#check @KWReverseCore.hardyBound_four
