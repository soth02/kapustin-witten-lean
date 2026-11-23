import Integral165

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PoissonInterior165

abbrev E := PoissonC161.E
abbrev D1 := E →L[ℝ] ℝ
abbrev D2 := E →L[ℝ] D1

noncomputable def kernel (x w : E) : ℝ :=
  (1 - ‖x‖ ^ 2) / (4 * Real.pi * ‖x - w‖ ^ 3)

noncomputable def jet1 (x w : E) : D1 := fderiv ℝ (fun z => kernel z w) x
noncomputable def jet2 (x w : E) : D2 := fderiv ℝ (fun z => jet1 z w) x

theorem kernel_eq (x : E) (w : PoissonC161.S) :
    kernel x w = PoissonC161.areaKernel x w := rfl

theorem kernel_joint_smooth (x w : E) (hne : x ≠ w) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun p : E × E => kernel p.1 p.2) (x, w) := by
  unfold kernel
  apply (contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)).div
    (contDiffAt_const.mul (((contDiffAt_fst.sub contDiffAt_snd).norm ℝ
      (sub_ne_zero.mpr hne)).pow 3))
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

theorem jet1_joint_smooth (x w : E) (hne : x ≠ w) :
    ContDiffAt ℝ 1 (fun p : E × E => jet1 p.1 p.2) (x, w) := by
  have hs : ContDiffAt ℝ 2
      (fun q : (E × E) × E => kernel q.2 q.1.2) ((x, w), x) :=
    (kernel_joint_smooth x w hne 2).comp ((x, w), x)
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp ((x, w), x) contDiffAt_fst))
  exact hs.fderiv contDiffAt_fst (by norm_num)

theorem jet2_joint_continuous (x w : E) (hne : x ≠ w) :
    ContinuousAt (fun p : E × E => jet2 p.1 p.2) (x, w) := by
  have hs : ContDiffAt ℝ 1
      (fun q : (E × E) × E => jet1 q.2 q.1.2) ((x, w), x) :=
    (jet1_joint_smooth x w hne).comp ((x, w), x)
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp ((x, w), x) contDiffAt_fst))
  exact (hs.fderiv (m := 0) contDiffAt_fst (by norm_num)).continuousAt

end PoissonInterior165
