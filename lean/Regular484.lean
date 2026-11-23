import Smooth474
import Algebra478
set_option autoImplicit false
open scoped Topology ContDiff
open KWCoordinateLaplacian
namespace KWKnotFrame484
 theorem sliceRegular1_of_C2 {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 f x) :
    SliceRegular1 f x := by
  constructor
  · exact (h.eventually (by norm_num)).mono (fun t ht => ht.differentiableAt (by norm_num))
  · have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
    have he : ContDiffAt ℝ 1 (fun t => (fderiv ℝ f t) 1) x := hd.clm_apply contDiffAt_const
    exact he.differentiableAt (by norm_num)
 theorem sliceRegular_of_C2 {f : Point → ℝ} {q : Point} (h : ContDiffAt ℝ 2 f q) :
    SliceRegular f q := by
  refine ⟨sliceRegular1_of_C2 ?_, sliceRegular1_of_C2 ?_, sliceRegular1_of_C2 ?_⟩
  · exact h.comp q.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  · exact h.comp q.2.1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  · exact h.comp q.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
 theorem model_regular (a c : ℝ) (ha : 0 < a) (q : Point) (hy : 0 < q.2.2) :
    SliceRegular (fun p => Real.log (2*a*p.2.2*KWEnergyStepC3AK083N361.Rp c p)) q :=
  sliceRegular_of_C2 (KWAssembly474.log_term_contDiffAt474 a c ha q hy)
 theorem scalar_regular (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (q : Point) (hy : 0 < q.2.2) : SliceRegular d.scalar q := by
  have ho : IsOpen KWMinimumTarget.scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  apply sliceRegular_of_C2
  exact (hs.contDiffAt (ho.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
end KWKnotFrame484
