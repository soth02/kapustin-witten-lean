import CoreSlotEnergy

/-! # Packet 023: the weighted Cauchy step (height version), proved on actual core points

`collarCauchy_actual : CollarCauchy`, i.e. `Ecollar v r ≤ √(Ehardy v r · E0 v r)` for every actual core field and radius:
the integrand `‖x‖²/(u 2)` equals `‖hardyPart‖·‖x‖` `σplus`-a.e. (positive height), so the inequality is Cauchy–Schwarz in
`L²(σplus)` between the actual Hardy block norm and the value norm.  Integrability/MemLp is supplied from the accepted
representatives before any integral is formed.  This closes candidate input 3; inputs 1 and 2 stay open. -/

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

theorem hardyPart_norm_le (y : AngularValue) : ‖hardyPart y‖ ≤ ‖y‖ := by
  have h := Real.sqrt_le_sqrt (hardyPart_norm_sq_le y)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

theorem memLp_hardyNorm {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    MemLp (fun u : sphere (0 : E3) 1 => ‖hardyPart (angularOutput v r u)‖) 2 σplus := by
  refine MemLp.of_le (angularOutput_memLp hv r) ?_ (ae_of_all _ fun u => ?_)
  · exact (continuous_norm.comp continuous_hardyPart).comp_aestronglyMeasurable (angularOutput_memLp hv r).1
  · rw [norm_norm]; exact hardyPart_norm_le _

theorem memLp_valueNorm {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    MemLp (fun u : sphere (0 : E3) 1 => ‖valueOutput v r u‖) 2 σplus :=
  (valueOutput_memLp hv r).norm

/-- Pointwise, at positive height: `‖x‖²/(u 2) = ‖hardyPart‖·‖x‖`. -/
theorem collar_integrand_eq (v : SliceCorrection) (r : ℝ) {u : sphere (0 : E3) 1} (hu : 0 < (u : E3) 2) :
    ‖valueOutput v r u‖ ^ 2 / (u : E3) 2 = ‖hardyPart (angularOutput v r u)‖ * ‖valueOutput v r u‖ := by
  rw [KWAngularOperator.hardyPart_angularOutput_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu,
    sq, div_eq_inv_mul, ← mul_assoc]

/-- **Candidate input 3 holds** on all actual core fields (height version). -/
theorem collarCauchy_actual : CollarCauchy := by
  intro v hv r hr
  have hF := memLp_hardyNorm hv hr
  have hG := memLp_valueNorm hv hr
  have hFn : ‖hF.toLp _‖ ^ 2 = Ehardy v r := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    unfold Ehardy
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with u hu
    show ⟪hF.toLp _ u, hF.toLp _ u⟫_ℝ = _
    rw [hu, real_inner_self_eq_norm_sq, norm_norm]
  have hGn : ‖hG.toLp _‖ ^ 2 = E0 v r := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    unfold E0
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp] with u hu
    show ⟪hG.toLp _ u, hG.toLp _ u⟫_ℝ = _
    rw [hu, real_inner_self_eq_norm_sq, norm_norm]
  have hinner : Ecollar v r = ⟪hF.toLp _, hG.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    unfold Ecollar
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp, ae_pos_height] with u hu1 hu2 hu3
    show _ = ⟪hF.toLp _ u, hG.toLp _ u⟫_ℝ
    rw [hu1, hu2, RCLike.inner_apply, conj_trivial, mul_comm]
    exact collar_integrand_eq v r hu3
  rw [hinner]
  calc ⟪hF.toLp _, hG.toLp _⟫_ℝ ≤ ‖hF.toLp _‖ * ‖hG.toLp _‖ := real_inner_le_norm _ _
    _ = Real.sqrt (Ehardy v r * E0 v r) := by
        rw [Real.sqrt_mul (Ehardy_nonneg v r), ← hFn, ← hGn, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]

end KWReverseCore

#print axioms KWReverseCore.collarCauchy_actual
