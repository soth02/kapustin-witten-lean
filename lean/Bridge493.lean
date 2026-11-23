import P3493
set_option autoImplicit false
noncomputable section
namespace KWP3493
open KWCoordinateLaplacian KWMinimumTarget KWTargetApproximation
open KWEnergyStepC3H2Model315.DDelta475

theorem diff_C2 (d : Data) (hS : ScalarSmooth d) (p : Point) (hy : 0 < p.2.2) :
    ContDiffAt ℝ 2 (KWEP2479.diff d) p := by
  apply (contDiffAt_two_of_scalarSmooth d hS p hy).sub
  change ContDiffAt ℝ 2 (fun q : Point => Real.log (q.2.2 * (q.1^2 + q.2.1^2 + 4/3*q.2.2^2))) p
  apply ContDiffAt.log
  · exact (contDiff_snd.snd.mul (((contDiff_fst.pow 2).add (contDiff_snd.fst.pow 2)).add
      (contDiff_const.mul (contDiff_snd.snd.pow 2)))).contDiffAt
  · exact (mul_pos hy (by positivity)).ne'

theorem diff_laplacian_hess (d : Data) (hS : ScalarSmooth d) (p : Point) (hy : 0 < p.2.2) :
    laplacian (KWEP2479.diff d) p = hessTrace (KWEP2479.diff d) p :=
  laplacian_eq_hessTrace _ _ (diff_C2 d hS p hy)

end KWP3493
