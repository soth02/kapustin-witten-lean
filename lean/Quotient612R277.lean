import Support608R277
import Face608R277
set_option autoImplicit false
noncomputable section
namespace KWHx612
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608
open scoped ContDiff

theorem test_memLp (v : X3 → CValue) (hv : Test603 v) : MemLp v 2 muX := by
  letI : IsFiniteMeasureOnCompacts muX := by unfold muX; infer_instance
  exact hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

noncomputable def q (v : X3 → CValue) (hv : Test603 v) : Carrier muX :=
  (test_memLp v hv).toLp v

theorem q_rep (v : X3 → CValue) (hv : Test603 v) : q v hv =ᵐ[muX] v :=
  (test_memLp v hv).coeFn_toLp

noncomputable def actionLp (d : KWTargetApproximation.Data) (v : X3 → CValue)
    (hv : Test603 v) (hc : ActionContinuous608 d v) : Carrier muX :=
  (d5_of_continuous d v hv hc).toLp (action603 d v)

theorem actionLp_rep (d : KWTargetApproximation.Data) (v : X3 → CValue)
    (hv : Test603 v) (hc : ActionContinuous608 d v) :
    actionLp d v hv hc =ᵐ[muX] action603 d v :=
  (d5_of_continuous d v hv hc).coeFn_toLp

theorem q_zero : q 0 test_zero603 = 0 := rfl

theorem actionLp_zero (d : KWTargetApproximation.Data) :
    actionLp d 0 test_zero603 (continuity_zero d) = 0 := by
  simp [actionLp, action_zero]


-- No normalization is applied to q: the physical test coordinates are unchanged.
theorem q_eq_iff (v w : X3 → CValue) (hv : Test603 v) (hw : Test603 w) :
    q v hv = q w hw ↔ v =ᵐ[muX] w :=
  (test_memLp v hv).toLp_eq_toLp_iff (test_memLp w hw)

end KWHx612
