import Balance658
import InnerLimit650
import Final652
import Potential459
set_option autoImplicit false
set_option pp.fullNames true
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Ball663
-- This is the requested type, not a supplied theorem or premise.
noncomputable def GreenRepBall459 : Prop :=
  ∀ (f : KWP7Ball459.Space → ℝ) (U : Set KWP7Ball459.Space), IsOpen U →
    closedBall 0 1 ⊆ U → ContDiffOn ℝ 2 f U →
    ∀ x ∈ ball (0 : KWP7Ball459.Space) 1,
      f x - KWP7Ball459.newton f x =
        ∫ z : sphere (0 : KWP7Ball459.Space) 1,
          (f z * fderiv ℝ (fun y => Inner650.gamma (y - x)) z z -
            Inner650.gamma (z - x) * fderiv ℝ f z z) ∂volume.toSphere
theorem space_bridge : Inner650.E = KWP7Ball459.Space := rfl
theorem axis_bridge (i : Fin 3) : Inner650.axis i = KWP7Ball459.axis i := rfl
end Ball663
#print Ball663.GreenRepBall459
#check Cutoff658.cutoff_green_balance
#check Shell640.outer_shell_limit_fderiv
#check Inner650.inner_shell_limit
#check Inner650.gamma_jet_off_zero
#check KWVolume652.ball_volume
#print Inner650.axis
#print KWP7Ball459.axis
#print Inner650.E
#print KWP7Ball459.Space
#print Inner650.gamma
#print Inner650.literalGreenField
#print Inner650.theta
#print Shell640.psi
#print Shell640.gradPsi
#print Shell640.chiD
#print KWP7Ball459.newton
#print KWP7Ball459.lap
#print KWP7Ball459.NewtonPotentialProp
#check KWP7Ball459.p7_of_two_suppliers
