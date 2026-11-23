/-
Packet 035, parent lane: the assembly of the signed singular-potential energy identity.

Unconditional content (no hypothesis at all):
* `inner_tangential_M`  — moving one `K_j` across the pairing of the actual tangential term with the
  actual singular block (skew-adjointness of `K_j`, review 018 `inner_formAct_K`);
* `norm_S_sq`           — the pointwise expansion of `‖T + h⁻¹ M(n) x‖²`.

Conditional content, with every premise named and retained explicitly:
* `norm_M_sq_of_symm`        — `‖M x‖² = ⟪x, M (M x)⟫` from self-adjointness of `M`;
  its premise is DISCHARGED here by the compiled lane-B theorem `KWSingular035B.inner_M_symm`, so
  `norm_S_sq_inner` and `singular_energy_identity_of_analysis` carry no fiber hypothesis;
* `singular_energy_identity_of` — `ES = ET + EM + EC` from the square/integral split, the weighted
  integration-by-parts seam (supplier: lane A) and the `EM` integral split.

These premises are RETAINED hypotheses, not accepted facts.  The plan's final target
`singular_energy_identity` has no hypothesis beyond `SliceCore v` and `0 < r`; this module states the
exact implication that reduces that target to its three suppliers.
-/
import SingularInterface
import SingularFiber

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular035I

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The cross pairing, with one `K_j` moved (unconditional) -/

/-- Skew-adjointness of every `K_j` turns the tangential/singular pairing into the sum the weighted
integration by parts acts on. -/
theorem inner_tangential_M (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ⟪tangentialTerm (angularOutput v r u), M (u : E3) (valueOutput v r u)⟫_ℝ
      = -∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ := by
  rw [tangential_of_S, sum_inner, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => inner_formAct_K j _ _

/-! ## 2. The pointwise square (unconditional) -/

/-- **Pointwise expansion of the signed singular sum.** -/
theorem norm_S_sq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ‖S v r u‖ ^ 2
      = ‖tangentialTerm (angularOutput v r u)‖ ^ 2
        + (-2) * ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2))
        + ‖M (u : E3) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2 := by
  rw [S_def, norm_add_sq_real, real_inner_smul_right, inner_tangential_M, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  field_simp

/-! ## 3. Self-adjointness of `M` turns the squared block into a pairing (conditional) -/

/-- With `M n` self-adjoint, the squared singular block is a pairing against `x`. -/
theorem norm_M_sq_of_symm (n : E3) (x : ValueVec)
    (hM : ∀ y z : ValueVec, ⟪M n y, z⟫_ℝ = ⟪y, M n z⟫_ℝ) :
    ‖M n x‖ ^ 2 = ⟪x, M n (M n x)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  exact hM x (M n x)

/-! ## 4. The assembly (conditional, every premise retained and named) -/

/-- **The exact implication reducing the plan's target to its three suppliers.**

`hMsymm` is the fiber premise (lane B: `M n` self-adjoint).
`hsplit` is the square expansion together with the separate integrability of the three pieces.
`hIBP` is the weighted integration-by-parts seam (lane A) in assembled operator form: the whole
cross integral equals `∫ ⟪x, C n x⟫ / h` minus `∫ ⟪x, A n (M n x)⟫ / h²`.
`hEM` is the additivity of the `EM` integral over its two pieces.

None of these is assumed anywhere else in the packet; each is a stated obligation. -/
theorem singular_energy_identity_of (v : SliceCorrection) (r : ℝ)
    (hMsymm : ∀ (n : E3) (y z : ValueVec), ⟪M n y, z⟫_ℝ = ⟪y, M n z⟫_ℝ)
    (hsplit : ES v r = ET v r
      + (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      + ∫ u : sphere (0 : E3) 1,
          ‖M (u : E3) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2 ∂σplus)
    (hIBP : (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus)
    (hEM : EM v r
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, M (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus) :
    ES v r = ET v r + EM v r + EC v r := by
  have hsq : (∫ u : sphere (0 : E3) 1,
        ‖M (u : E3) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2 ∂σplus)
      = ∫ u : sphere (0 : E3) 1,
        ⟪valueOutput v r u, M (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
          / ((u : E3) 2) ^ 2 ∂σplus := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [norm_M_sq_of_symm (u : E3) (valueOutput v r u) (hMsymm (u : E3))]
  have hEC : EC v r = ∫ u : sphere (0 : E3) 1,
      ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus := rfl
  rw [hsplit, hIBP, hsq, hEM, hEC]
  ring

/-! ## 5. The fiber premise is discharged by the compiled lane-B algebra -/

/-- `M n` is self-adjoint on every actual fiber (lane B, compiled: `KWSingular035B.inner_M_symm`). -/
theorem M_selfAdjoint : ∀ (n : E3) (y z : ValueVec), ⟪M n y, z⟫_ℝ = ⟪y, M n z⟫_ℝ :=
  fun n y z => KWSingular035B.inner_M_symm n y z

/-- **Unconditional pointwise square, in the pairing form the weighted seam consumes.** -/
theorem norm_S_sq_inner (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ‖S v r u‖ ^ 2
      = ‖tangentialTerm (angularOutput v r u)‖ ^ 2
        + (-2) * ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2))
        + ⟪valueOutput v r u, M (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2 := by
  rw [norm_S_sq, norm_M_sq_of_symm (u : E3) (valueOutput v r u) (M_selfAdjoint (u : E3))]

/-- **The remaining implication after lane B.**  Only the two analytic premises are retained:
`hsplit` (square expansion plus separate integrability) and `hIBP` (the weighted integration-by-parts
seam), together with `hEM` (additivity of the `EM` integral). No fiber hypothesis remains. -/
theorem singular_energy_identity_of_analysis (v : SliceCorrection) (r : ℝ)
    (hsplit : ES v r = ET v r
      + (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      + ∫ u : sphere (0 : E3) 1,
          ‖M (u : E3) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2 ∂σplus)
    (hIBP : (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus)
    (hEM : EM v r
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, M (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus) :
    ES v r = ET v r + EM v r + EC v r :=
  singular_energy_identity_of v r M_selfAdjoint hsplit hIBP hEM

end KWSingular035I
