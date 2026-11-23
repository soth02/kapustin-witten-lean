import Cutoff618
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace KWNewtonCutoff618
open KWP7Ball459

/-- Candidate derivative of the 459 potential at 0: `d/dx ‖x - z‖⁻¹ |_{x=0} = ⟪z, ·⟫ / ‖z‖³`. -/
noncomputable def newtonGrad0 (f : Space → ℝ) : Space →L[ℝ] ℝ :=
  -∫ z in ball (0:Space) 1, (lap f z / (4 * Real.pi * ‖z‖ ^ 3)) • innerSL ℝ z

/-- First unsolved step (disposition (ii)): the 610 R3 cutoff/uniform-limit seam, i.e. the
conclusion of `hasFDerivAt_of_tendstoUniformlyOnFilter` for the truncated potentials. -/
noncomputable def NewtonDerivAtZeroProp : Prop :=
  ∀ (f : Space → ℝ) (M0 M2 : ℝ), BallData f 0 1 M0 M2 →
    HasFDerivAt (newton f) (newtonGrad0 f) 0

/-- Receipt: clause (a) follows from the open step. -/
theorem clause_a_of_step (h : NewtonDerivAtZeroProp) (f : Space → ℝ) (M0 M2 : ℝ)
    (hd : BallData f 0 1 M0 M2) : DifferentiableAt ℝ (newton f) 0 :=
  (h f M0 M2 hd).differentiableAt

/-- Receipt: under the open step, clause (d) is exactly the operator-norm bound on `newtonGrad0`
(the remaining 610 R4 computation, `J = 4 pi`). -/
theorem clause_d_iff_of_step (h : NewtonDerivAtZeroProp) (f : Space → ℝ) (M0 M2 : ℝ)
    (hd : BallData f 0 1 M0 M2) :
    ‖fderiv ℝ (newton f) 0‖ ≤ M2 ↔ ‖newtonGrad0 f‖ ≤ M2 := by
  rw [(h f M0 M2 hd).fderiv]

/-- The open step split along the hinted seam: the three binders of
`hasFDerivAt_of_tendstoUniformlyOnFilter` (kept as explicit hypotheses) give the step. -/
theorem step_of_uniform_binders {ι : Type} {l : Filter ι} [l.NeBot] (f : Space → ℝ)
    (F : ι → Space → ℝ) (F' : ι → Space → Space →L[ℝ] ℝ) (g' : Space → Space →L[ℝ] ℝ)
    (hg0 : g' 0 = newtonGrad0 f)
    (h1 : TendstoUniformlyOnFilter F' g' l (nhds 0))
    (h2 : ∀ᶠ n : ι × Space in l ×ˢ nhds 0, HasFDerivAt (F n.1) (F' n.1 n.2) n.2)
    (h3 : ∀ᶠ y in nhds 0, Filter.Tendsto (fun n => F n y) l (nhds (newton f y))) :
    HasFDerivAt (newton f) (newtonGrad0 f) 0 := by
  rw [← hg0]
  exact hasFDerivAt_of_tendstoUniformlyOnFilter h1 h2 h3

end KWNewtonCutoff618
