import Main702
import Main686
import HBarL1b680
import Mathlib.Analysis.Calculus.ContDiff.Basic
set_option autoImplicit false
open scoped Topology ContDiff
namespace KWHBar707
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget

theorem regular1_of_contDiffAt {f : ℝ → ℝ} {a : ℝ}
    (h : ContDiffAt ℝ 2 f a) : SliceRegular1 f a := by
  constructor
  · exact (h.eventually (by norm_num)).mono (fun _ ht => ht.differentiableAt (by norm_num))
  · have hd : ContDiffAt ℝ 1 (fderiv ℝ f) a := h.fderiv_right (by norm_num)
    exact hd.differentiableAt (by norm_num) |>.clm_apply (differentiableAt_const 1)

theorem scalarSmooth_sliceRegular (d : Data) (h : ScalarSmooth d)
    (p : Point) (hy : 0 < p.2.2) : SliceRegular d.scalar p := by
  have hop : IsOpen scalarHalfSpace := isOpen_lt continuous_const (continuous_snd.snd)
  have hc : ContDiffAt ℝ 2 d.scalar p :=
    (h.contDiffAt (hop.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨regular1_of_contDiffAt ?_, regular1_of_contDiffAt ?_, regular1_of_contDiffAt ?_⟩
  · exact hc.comp p.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  · exact hc.comp p.2.1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  · exact hc.comp p.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
end KWHBar707
