import Input1StepBSymbols
import Input1StepBHiggs
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepBOperator

theorem nablaCartesian_project (s : Fin 4) (f : Space → V) (q : Space) (j : Fin 3)
    (hf : DifferentiableAt ℝ f q) :
    nablaCartesian (fun x => project s (f x)) q j = project s (nablaCartesian f q j) := by
  have hd : fderiv ℝ (fun x => project s (f x)) q = (project s).comp (fderiv ℝ f q) :=
    ((project s).hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  have comm : diagonalAd (modelConnection q j) (project s (f q)) =
      project s (diagonalAd (modelConnection q j) (f q)) := by
    simpa only [← connection_axis q j] using axis_project s (modelConnection q j 2) (f q)
  simp only [nablaCartesian, hd, ContinuousLinearMap.comp_apply, comm, map_add]

theorem Xi2_model (f : Space → V) (q : Space) :
    Xi2 f q = nablaCartesian f q 2 + gamma1 (nablaCartesian f q 0) +
      gamma2 (nablaCartesian f q 1) +
      potential (modelHiggs q 0 0) (modelHiggs q 0 1) (modelHiggs q 2 2) (f q) := by
  obtain ⟨h0,h1,h2⟩ := higgs_components q
  unfold Xi2 potential
  rw [← h0, ← h1, ← h2]
  abel

/-- The four extended sector maps commute with the original Cartesian operator, including its
fourth complex output row (ct + i b3)/2. -/
theorem Xi2_project (s : Fin 4) (f : Space → V) (q : Space) (hf : DifferentiableAt ℝ f q) :
    Xi2 (fun x => project s (f x)) q = project s (Xi2 f q) := by
  simp only [Xi2_model, nablaCartesian_project s f q _ hf, gamma1_project, gamma2_project,
    potential_project, map_add]

end Input1StepBOperator
#print axioms Input1StepBOperator.Xi2_project
