/-
Packet 041, lane B: the CONDITIONAL collar bound for the cross-term energy `EC`.

Given only the fiber-operator norm bound `‖C n z‖ ≤ 18 ‖z‖` for unit directions `n` (hypothesis
`hC`, proved independently in lane A and NOT imported here), the cross energy is bounded below by
the collar energy:

    `-(18 * KWReverseCore.Ecollar v r) ≤ KWSingular035.EC v r`.

Route: Cauchy-Schwarz `|⟪x, C n x⟫| ≤ ‖x‖ ‖C n x‖ ≤ 18 ‖x‖²` pointwise, divided by the height on
the `σplus`-a.e. positive-height set supplied by the accepted `KWAngularCoreSymmetry.ae_pos_height`,
then `integral_mono_ae`.  The equator is a `σplus`-null set and is NOT deleted from a universal
pointwise claim: the pointwise inequality is stated with an explicit positivity hypothesis and used
only `∂σplus`-a.e.

Integrability of BOTH integrands is PROVED, never hypothesised:
* the `EC` integrand from the accepted `KWSingular036Q.IC_premise`;
* the `Ecollar` integrand from the accepted collar-clipping lemma
  `KWSingular036P.integrable_div_height_pow` at `k = 1`.
Totalisation of the Bochner integral is not used as a substitute for either.  No support,
positivity or integrability predicate appears in the conclusion.

Nothing in this file imports or depends on lane A.
-/
import ActualSixth040

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCollar041

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037 KWFinite038
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection} {r : ℝ}

/-! ## 1. Integrability of the two integrands -/

/-- The literal `Ecollar` integrand is `σplus`-integrable on the actual core at positive radius.
The numerator is continuous and vanishes wherever the sampled core field vanishes, so the accepted
collar-clipping lemma applies at `k = 1`; `pow_one` matches the literal `/ (u : E3) 2`. -/
theorem integrable_collar_integrand (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ‖valueOutput v r u‖ ^ 2 / ((u : E3) 2)) σplus := by
  refine (integrable_div_height_pow hv hr 1
    (fun u : sphere (0 : E3) 1 => ‖valueOutput v r u‖ ^ 2) ?_ ?_).congr
    (Filter.Eventually.of_forall fun u => ?_)
  · simp only [norm_sq_slot_sum]
    exact continuous_finset_sum _ fun s _ =>
      (continuous_valueOutput_slot hv r s).mul (continuous_valueOutput_slot hv r s)
  · intro u hval _
    simp only [norm_sq_slot_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show valueOutput v r u s = slotFun v s (polarR r u) from rfl, hval s, zero_mul]
  · simp only [pow_one]

/-- The scaled collar integrand is `σplus`-integrable. -/
theorem integrable_neg_collar_integrand (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      -18 * (‖valueOutput v r u‖ ^ 2 / ((u : E3) 2))) σplus :=
  (integrable_collar_integrand hv hr).const_mul _

/-- The literal `EC` integrand is `σplus`-integrable: the accepted review-036 premise. -/
theorem integrable_EC_integrand (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)) σplus :=
  KWSingular036Q.IC_premise hv hr

/-! ## 2. The pointwise Cauchy-Schwarz consequence of the hypothesised norm bound -/

/-- Cauchy-Schwarz against the hypothesised fiber bound, at one direction, with an explicit
positivity hypothesis on the height: nothing is deleted. -/
theorem collar_div_height
    (hC : ∀ n : E3, ‖n‖ = 1 → ∀ z : ValueVec, ‖KWSingular035.C n z‖ ≤ 18 * ‖z‖)
    {u : sphere (0 : E3) 1} (hu : 0 < (u : E3) 2) :
    -18 * (‖valueOutput v r u‖ ^ 2 / ((u : E3) 2))
      ≤ ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) := by
  have hn : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hxn : (0 : ℝ) ≤ ‖valueOutput v r u‖ := norm_nonneg _
  have hb : ‖C ((u : E3)) (valueOutput v r u)‖ ≤ 18 * ‖valueOutput v r u‖ :=
    hC ((u : E3)) hn (valueOutput v r u)
  have habs : |⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ|
      ≤ ‖valueOutput v r u‖ * ‖C ((u : E3)) (valueOutput v r u)‖ :=
    abs_real_inner_le_norm _ _
  have hneg : -|⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ|
      ≤ ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ := neg_abs_le _
  have hnum : -18 * ‖valueOutput v r u‖ ^ 2
      ≤ ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ := by
    nlinarith [mul_le_mul_of_nonneg_left hb hxn, habs, hneg, hxn]
  have hd : (0 : ℝ) ≤ (⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ
      - (-18 * ‖valueOutput v r u‖ ^ 2)) / ((u : E3) 2) :=
    div_nonneg (by linarith) hu.le
  rw [sub_div] at hd
  rw [← mul_div_assoc]
  linarith

/-! ## 3. The integrated conditional bound -/

/-- **Lane B of packet 041.**  Conditional on the fiber-operator norm bound `hC` for unit
directions, the actual cross energy is bounded below by `-18` times the actual collar energy, on
the actual core at any positive sampling radius. -/
theorem collarBound_of_cBound041
    (hC : ∀ n : E3, ‖n‖ = 1 → ∀ z : ValueVec, ‖KWSingular035.C n z‖ ≤ 18 * ‖z‖)
    {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    -(18 * KWReverseCore.Ecollar v r) ≤ KWSingular035.EC v r := by
  have hmono :
      ∫ u : sphere (0 : E3) 1,
          -18 * (‖valueOutput v r u‖ ^ 2 / ((u : E3) 2)) ∂σplus
        ≤ ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus := by
    refine integral_mono_ae (integrable_neg_collar_integrand hv hr)
      (integrable_EC_integrand hv hr) ?_
    filter_upwards [KWAngularCoreSymmetry.ae_pos_height] with u hu
    exact collar_div_height hC hu
  have hleft :
      ∫ u : sphere (0 : E3) 1,
          -18 * (‖valueOutput v r u‖ ^ 2 / ((u : E3) 2)) ∂σplus
        = -(18 * KWReverseCore.Ecollar v r) := by
    rw [integral_const_mul, KWReverseCore.Ecollar]
    ring
  rw [hleft] at hmono
  exact hmono

end KWCollar041

#print axioms KWCollar041.integrable_collar_integrand
#print axioms KWCollar041.integrable_EC_integrand
#print axioms KWCollar041.collar_div_height
#print axioms KWCollar041.collarBound_of_cBound041

#check @KWCollar041.collarBound_of_cBound041
