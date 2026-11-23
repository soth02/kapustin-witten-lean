import Bridge493
import Join493
set_option autoImplicit false
noncomputable section
namespace KWTransport500
open KWP3493 KWP7Ball459 KWMinimumTarget KWTargetApproximation
noncomputable def pointCLM : Space →L[ℝ] KWCoordinateLaplacian.Point :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))
theorem pointCLM_apply (q : Space) : pointCLM q = point q := rfl

theorem diffE_C2 (d : Data) (hS : ScalarSmooth d) :
    ContDiffOn ℝ 2 (diffE d) {q : Space | 0 < q 2} := by
  intro q hq
  have hf := diff_C2 d hS (point q) hq
  change ContDiffWithinAt ℝ 2 (fun q => KWEP2479.diff d (pointCLM q)) _ q
  exact (hf.comp q pointCLM.contDiff.contDiffAt).contDiffWithinAt
end KWTransport500
