import EP45S1464

/-!
# Controls464 (job energy-stepc3-ep45-typed-s1-r1-repair-lean-464)

Export composing `EP5t_of_ScalarDecay` with the accepted-review export `S8Concl_of_MW43_EP4F_smooth` (446 review
src/ReviewSmooth446R.lean), C1 re-exports of accepted 446 rows, and an A = 0 non-vacuity datum for `ScalarDecay`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.Controls464

open KWA3StaticSlices KWEnergyStepC3H2Model315 EP6Typed432 EP45Typed446 EP45S1464

/-- Export (C2 object): EP5t is discharged by `ScalarDecay`; `EP4F`, `MW43 C2` and E-A1 stay named. -/
theorem S8Concl_of_MW43_EP4F_ScalarDecay (d : KWTargetApproximation.Data) (R0 C2 A Rs : ℝ) (hMW : MW43 C2)
    (ha : 0 < d.a) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs) (hS : KWMinimumTarget.ScalarSmooth d)
    (hDec : ScalarDecay d A Rs) (h4 : EP4F d A Rs) (hR0 : r1s A Rs ≤ R0)
    (hEA1 : 4 * C2 * ((53 * A * Rs + 10 * d.a) / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  ReviewSmooth446R.S8Concl_of_MW43_EP4F_smooth d R0 C2 A Rs hMW ha hA hRs hS h4
    (EP5t_of_ScalarDecay d A Rs ha hRs hDec) hR0 hEA1

/-- C1 (compiled reference to accepted 446 row): the unconditioned gradient/fderiv transfer fails at `fK`. -/
theorem c1_transfer_fails :
    ¬ DifferentiableAt ℝ fK bK := fK_not_differentiableAt

/-- C1 (compiled reference to accepted 446 review row R-SM): the non-differentiable scalar fails `ScalarSmooth`. -/
theorem c1_not_scalarSmooth_sK (d : KWTargetApproximation.Data) :
    ¬ KWMinimumTarget.ScalarSmooth { d with scalar := sK } :=
  ReviewSmooth446R.not_scalarSmooth_sK d

/-- Scalar equal to the charge-two background `U2` on the spatial slice. -/
def sU2 (q : KWCoordinateLaplacian.Point) : ℝ := Real.log (q.2.2 * (q.1 ^ 2 + q.2.1 ^ 2 + 4 / 3 * q.2.2 ^ 2))

/-- Non-vacuity of `ScalarDecay` alone at `A = 0` (NOT a joint ScalarSmooth/S1 datum). -/
theorem scalarDecay_sU2 (d : KWTargetApproximation.Data) (Rs : ℝ) :
    ScalarDecay { d with scalar := sU2 } 0 Rs := by
  intro z _ _
  have e : KWTargetApproximation.U { d with scalar := sU2 } (insertTime 0 z) - U2 (insertTime 0 z) = 0 := by
    rw [U_insert, U2_insert]; simp [sU2]
  rw [e]; simp

/-- EP5t at the `sU2` datum from the new row (non-vacuity of `EP5t_of_ScalarDecay`'s hypotheses at A = 0). -/
theorem ep5t_sU2 (d : KWTargetApproximation.Data) (Rs : ℝ) (ha : 0 < d.a) (hRs : 4 * d.a ≤ Rs) :
    EP5t { d with scalar := sU2 } 0 Rs :=
  EP5t_of_ScalarDecay _ 0 Rs ha hRs (scalarDecay_sU2 d Rs)

end KWEnergyStepC3H2Model315.Controls464
