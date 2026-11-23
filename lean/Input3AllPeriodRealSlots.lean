import Input3AllPeriodRealMode
open Set Filter KWTargetPerturbation KWMW268 KWFmu370 CubeOrthogonality1160 GmOffDiagSym159 Input3SeparatedKernel
open MWLitLprimePhysicalLinearMap772
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem realMode_diff (k : ℕ) (n : Lattice) (w : ℝ→Vec) {p : Point} (hw : DifferentiableAt ℝ w (p 3)) :
    DifferentiableAt ℝ (realMode k n w) p := by
  have ph : DifferentiableAt ℝ (fun z : Point => phase (a k) n (horizontal z)) p := by
    have hcast (j : Fin 3) : DifferentiableAt ℝ (fun z : Point => (z j.castSucc : ℂ)) p :=
      Complex.ofRealCLM.differentiableAt.comp p (differentiableAt_apply j.castSucc p)
    unfold phase horizontal
    fun_prop (disch := first | apply hcast | assumption)
  exact realize.differentiableAt.comp p (ph.smul (hw.comp p (differentiableAt_apply (3:Fin 4) p)))

theorem realMode_horizontal (k : ℕ) (n : Lattice) (w : ℝ→Vec) {p : Point} (hw : DifferentiableAt ℝ w (p 3)) (j : Fin 3) :
    fderiv ℝ (realMode k n w) p (Pi.single j.castSucc 1) =
    realize ((Complex.I*(frequency k n j:ℂ)) • (phase (a k) n (horizontal p) • w (p 3))) := by
  rw [←(realMode_diff k n w hw).lineDeriv_eq_fderiv]
  simp only [lineDeriv,realMode,horizontal_axis,height_axis]
  have h := (phase_deriv k n (horizontal p) j).smul_const (w (p 3))
  have h' := realize.hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [Function.comp_def,smul_smul] using h'.deriv

theorem realMode_vertical (k : ℕ) (n : Lattice) (w : ℝ→Vec) {p : Point} {d : Vec} (hw : HasDerivAt w d (p 3)) :
    fderiv ℝ (realMode k n w) p (Pi.single 3 1) = realize (phase (a k) n (horizontal p) • d) := by
  rw [←(realMode_diff k n w hw.differentiableAt).lineDeriv_eq_fderiv]
  simp only [lineDeriv,realMode,horizontal_vertical,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  have h := realize.hasFDerivAt.comp_hasDerivAt (p 3) (hw.const_smul (phase (a k) n (horizontal p)))
  have ht : HasDerivAt (fun t : ℝ => p 3+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add _
  have e := h.scomp_of_eq 0 ht (add_zero _).symm
  simpa only [Function.comp_def,one_smul] using e.deriv

theorem realMode_projection (k : ℕ) (n : Lattice) (w : ℝ→Vec) (x : Space)
    (ht : Tendsto (fun t => (cR KWXprimeU0.PiCoord).mulVec (w t)) (𝓝[<] 4) (𝓝 0)) :
    Tendsto (fun t => KWXprimeU0.PiPlus (realize (phase (a k) n x • w t))) (𝓝[<] 4) (𝓝 0) := by
  simp_rw [real_projected,Matrix.mulVec_smul]
  have hv := ht.const_smul (phase (a k) n x)
  simpa only [smul_zero,map_zero,Function.comp_def] using realize.continuous.continuousAt.tendsto.comp hv

end Input3AllPeriod
