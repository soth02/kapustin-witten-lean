import EP45Typed446

/-!
# ReviewSmooth446R (reviewer addition, review of energy-stepc3-ep45-typed-lean-446; not part of the submission)

R-SM: the pinned environment already contains `KWMinimumTarget.ScalarSmooth d := ContDiffOn ℝ ⊤ d.scalar scalarHalfSpace`
(a conjunct of `KWMinimumTarget.ScalarData`, the hypothesis of `MinimumKWTarget`). It implies the producer's "missing clause"
`ScalarDiff`, so card row (b) differentiability is available from a pinned predicate.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.ReviewSmooth446R

open KWA3StaticSlices KWEnergyStepC3H2Model315 EP6Typed432 EP45Typed446

theorem scalarDiff_of_scalarSmooth (d : KWTargetApproximation.Data) (h : KWMinimumTarget.ScalarSmooth d) :
    ScalarDiff d := by
  intro z hz
  have ho : IsOpen KWMinimumTarget.scalarHalfSpace := isOpen_lt continuous_const (Continuous.snd continuous_snd)
  have hmem : KWScalarCoordinateBridge.spatialPoint (insertTime 0 z) ∈ KWMinimumTarget.scalarHalfSpace :=
    insertTime_pos z hz
  have hc : DifferentiableAt ℝ d.scalar (KWScalarCoordinateBridge.spatialPoint (insertTime 0 z)) :=
    (h.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ KWScalarCoordinateBridge.spatialPoint (insertTime 0 z) := by
    unfold KWScalarCoordinateBridge.spatialPoint
    fun_prop
  exact hc.comp _ hs

/-- (b)+(c) for E-P4t from the pinned `ScalarSmooth`: `ScalarSmooth d → EP4F d A Rs → EP4t d A Rs`. -/
theorem EP4t_of_EP4F_smooth (d : KWTargetApproximation.Data) (A Rs : ℝ) (hS : KWMinimumTarget.ScalarSmooth d)
    (h : EP4F d A Rs) : EP4t d A Rs :=
  EP4t_of_EP4F d A Rs (scalarDiff_of_scalarSmooth d hS) h

/-- The producer's conditional export with the pinned `ScalarSmooth` in place of the new `ScalarDiff`. -/
theorem S8Concl_of_MW43_EP4F_smooth (d : KWTargetApproximation.Data) (R0 C2 A Rs : ℝ) (hMW : MW43 C2)
    (ha : 0 < d.a) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs) (hS : KWMinimumTarget.ScalarSmooth d) (h4 : EP4F d A Rs)
    (h5 : EP6Typed432.EP5t d A Rs) (hR0 : EP6Typed432.r1s A Rs ≤ R0)
    (hconst : 4 * C2 * ((53 * A * Rs + 10 * d.a) / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  S8Concl_of_MW43_EP4F d R0 C2 A Rs hMW ha hA hRs (scalarDiff_of_scalarSmooth d hS) h4 h5 hR0 hconst

/-- The producer's C1 witness is NOT a counterexample to the pinned predicate: `sK` data fail `ScalarSmooth`. -/
theorem not_scalarSmooth_sK (d : KWTargetApproximation.Data) :
    ¬ KWMinimumTarget.ScalarSmooth { d with scalar := sK } :=
  fun h => not_scalarDiff_sK d (scalarDiff_of_scalarSmooth _ h)

end KWEnergyStepC3H2Model315.ReviewSmooth446R
