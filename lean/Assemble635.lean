import Kernel635

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Convolution
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

/-- S4 = binder `h1` of `hasFDerivAt_of_tendstoUniformlyOnFilter` (the remaining step). -/
def BinderH1Prop : Prop :=
  ∀ (f : Space → ℝ) (M0 M2 : ℝ), BallData f 0 1 M0 M2 →
    TendstoUniformlyOnFilter (F' f) (g' f) (𝓝[>] (0:ℝ)) (𝓝 (0:Space))

/-- Assembly: `h1` together with the compiled `binder_h2`, `binder_h3`, `g'_zero` gives the step. -/
theorem step_of_h1 (h : BinderH1Prop) : NewtonDerivAtZeroProp := by
  intro f M0 M2 hd
  rw [← g'_zero f]
  exact hasFDerivAt_of_tendstoUniformlyOnFilter (h f M0 M2 hd) (binder_h2 hd) (binder_h3 hd)

theorem clause_a_of_h1 (h : BinderH1Prop) (f : Space → ℝ) (M0 M2 : ℝ)
    (hd : BallData f 0 1 M0 M2) : DifferentiableAt ℝ (newton f) 0 :=
  clause_a_of_step (step_of_h1 h) f M0 M2 hd

theorem clause_d_of_h1_vol (h : BinderH1Prop) (hV : VolBallProp) (f : Space → ℝ) (M0 M2 : ℝ)
    (hd : BallData f 0 1 M0 M2) : ‖fderiv ℝ (newton f) 0‖ ≤ M2 :=
  clause_d_of_step_vol (step_of_h1 h) hV f M0 M2 hd

end KWNewtonCutoff635
