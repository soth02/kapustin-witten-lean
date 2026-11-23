/-
Packet 041, part 6: integrate the accepted finite one-sixth certificate over the actual
hemisphere.

The accepted `KWSixth040.actualSixth040 : KWFinite038.SixthTarget` is a statement about 24
numbers at one direction: `0 ≤ Qfib n z + (n 2)^2 / 6 * ‖z‖^2` for every unit `n` and every
fiber vector `z`.  This module turns that pointwise fact into the weighted integral statement

    `-(KWReverseCore.E0 v r / 6) ≤ KWSingular035.EM v r`

on the ACTUAL core (`SliceCore v`) at ANY positive sampling radius, with the actual `σplus`
measure and the actual height `(u : E3) 2`.

Scope disclosed explicitly (plan 041): the division by the height square is performed on the
`σplus`-almost-everywhere positive-height set supplied by the accepted
`KWAngularCoreSymmetry.ae_pos_height`; the equator is a `σplus`-null set and is NOT silently
deleted from a universal pointwise claim — the pointwise inequality below is stated and used
only `∂σplus`-a.e., and the passage to integrals is `integral_mono_ae`, which needs exactly
that.  Integrability of both sides is proved, never assumed: the `EM` integrand from the
accepted weighted pair `KWSingular036P.integrable_inner_M_M` / `integrable_inner_A_M`, and the
`E0` integrand from `KWPrincipal034.integrable_norm_sq_value`.  Totalisation of the Bochner
integral is not used as a substitute for either.

No new mathematics about the operators is introduced here.
-/
import ActualSixth040

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWIntegrated041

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

/-- The literal `EM` integrand is the difference of the two accepted weighted integrands. -/
theorem EM_integrand_split (u : sphere (0 : E3) 1) :
    ⟪valueOutput v r u,
        M ((u : E3)) (M ((u : E3)) (valueOutput v r u))
          - A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2
      = ⟪valueOutput v r u, M ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2
        - ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
            / ((u : E3) 2) ^ 2 := by
  rw [inner_sub_right, sub_div]

/-- The `EM` integrand is `σplus`-integrable on the actual core at positive radius. -/
theorem integrable_EM_integrand (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u,
        M ((u : E3)) (M ((u : E3)) (valueOutput v r u))
          - A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2) σplus := by
  have h := (integrable_inner_M_M hv hr).sub (integrable_inner_A_M hv hr)
  refine h.congr ?_
  filter_upwards with u
  simp only [Pi.sub_apply, EM_integrand_split u]

/-- The scaled value-norm integrand is `σplus`-integrable. -/
theorem integrable_neg_sixth_norm_sq (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      -(1/6 : ℝ) * ‖valueOutput v r u‖ ^ 2) σplus :=
  (integrable_norm_sq_value hv r).const_mul _

/-! ## 2. The pointwise consequence of the accepted finite certificate -/

/-- Dividing the accepted finite certificate by a strictly positive height square.  Stated for a
single direction with an explicit positivity hypothesis: nothing is deleted. -/
theorem sixth_div_height_sq {u : sphere (0 : E3) 1} (hu : 0 < (u : E3) 2) :
    -(1/6 : ℝ) * ‖valueOutput v r u‖ ^ 2
      ≤ ⟪valueOutput v r u,
          M ((u : E3)) (M ((u : E3)) (valueOutput v r u))
            - A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2 := by
  have hn : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsq : (0 : ℝ) < ((u : E3) 2) ^ 2 := by positivity
  have hfin := KWSixth040.actualSixth040 ((u : E3)) hn (valueOutput v r u)
  -- `hfin : 0 ≤ Qfib n x + n 2 ^ 2 / 6 * ‖x‖ ^ 2`, with `Qfib n x` the literal `EM` numerator.
  have hQ : KWFinite038.Qfib ((u : E3)) (valueOutput v r u)
      = ⟪valueOutput v r u,
          M ((u : E3)) (M ((u : E3)) (valueOutput v r u))
            - A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ := rfl
  rw [hQ] at hfin
  have hne : ((u : E3) 2) ^ 2 ≠ 0 := ne_of_gt hsq
  have hrw : ⟪valueOutput v r u,
        M ((u : E3)) (M ((u : E3)) (valueOutput v r u))
          - A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2
      = (⟪valueOutput v r u,
            M ((u : E3)) (M ((u : E3)) (valueOutput v r u))
              - A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
          + ((u : E3) 2) ^ 2 / 6 * ‖valueOutput v r u‖ ^ 2) / ((u : E3) 2) ^ 2
        - (1/6 : ℝ) * ‖valueOutput v r u‖ ^ 2 := by
    field_simp
    ring
  rw [hrw]
  have hnn := div_nonneg hfin hsq.le
  linarith

/-! ## 3. The integrated statement -/

/-- **Part 6 of packet 041.**  The accepted finite one-sixth certificate, integrated against the
actual `σplus` measure on the actual core at any positive sampling radius. -/
theorem integratedSixth041 {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    -(KWReverseCore.E0 v r / 6) ≤ KWSingular035.EM v r := by
  have hmono :
      ∫ u : sphere (0 : E3) 1, -(1/6 : ℝ) * ‖valueOutput v r u‖ ^ 2 ∂σplus
        ≤ ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u,
              M ((u : E3)) (M ((u : E3)) (valueOutput v r u))
                - A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus := by
    refine integral_mono_ae (integrable_neg_sixth_norm_sq hv r)
      (integrable_EM_integrand hv hr) ?_
    filter_upwards [KWAngularCoreSymmetry.ae_pos_height] with u hu
    exact sixth_div_height_sq hu
  have hleft :
      ∫ u : sphere (0 : E3) 1, -(1/6 : ℝ) * ‖valueOutput v r u‖ ^ 2 ∂σplus
        = -(KWReverseCore.E0 v r / 6) := by
    rw [integral_const_mul, KWReverseCore.E0]
    ring
  rw [hleft] at hmono
  exact hmono

end KWIntegrated041

#print axioms KWIntegrated041.integrable_EM_integrand
#print axioms KWIntegrated041.sixth_div_height_sq
#print axioms KWIntegrated041.integratedSixth041
