import Input3AllPeriodRealMode
import Input3AllPeriodForcingProfile
open Set Filter GmOffDiagSym159 KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3AllPeriod Input3SeparatedKernel
open CubeOrthogonality1160 (phase)
open Input3OriginalProjectors (band)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

def angle (k : ℕ) (n : Lattice) : Point →L[ℝ] ℂ :=
  Complex.I • ∑ j : Fin 3, (frequency k n j:ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j.castSucc))

theorem angle_apply (k : ℕ) (n : Lattice) (v : Point) : angle k n v =
    Complex.I * ∑ j : Fin 3, (frequency k n j:ℂ)*(v j.castSucc:ℂ) := by
  simp only [angle,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Complex.ofRealCLM_apply,smul_eq_mul]

theorem phase_angle (k : ℕ) (n : Lattice) (v : Point) : phase (a k) n (horizontal v)=Complex.exp (angle k n v) := by
  rw [angle_apply];rfl

def term (k : ℕ) (n : Lattice) (w : ℝ→Vec) (p : Point) : Vec := Complex.exp (angle k n p) • w (p 3)

def tangent (k : ℕ) (n : Lattice) (v : Point) : Vec→L[ℝ]Vec :=
  angle k n v • ContinuousLinearMap.id ℝ Vec + (v 3) • matrixAction (symbol k n)

def normal (v : Point) : Vec→L[ℝ]Vec := (v 3) • matrixAction Ac

theorem term_norm (k : ℕ) (n : Lattice) (w : ℝ→Vec) (p : Point) : ‖term k n w p‖=‖w (p 3)‖ := by
  rw [term,norm_smul,←phase_angle,Input3AllPeriodSeparation.phase_norm (a_pos k),one_mul]

theorem term_jet (k : ℕ) (n : Lattice) (w : ℝ→Vec) (p : Point)
    (h : HasDerivAt w ((generator k n (p 3)).mulVec (w (p 3))) (p 3)) :
    DifferentiableAt ℝ (term k n w) p ∧ ∀ v : Point,
    fderiv ℝ (term k n w) p v = tangent k n v (term k n w p) + (p 3)⁻¹ • normal v (term k n w p) := by
  let P : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have hp : HasFDerivAt (fun t : Point => t 3) P p := P.hasFDerivAt
  have H := ((angle k n).hasFDerivAt (x:=p)).cexp.smul (h.hasFDerivAt.comp p hp)
  refine ⟨H.differentiableAt,fun v => ?_⟩
  rw [show fderiv ℝ (term k n w) p=_ from H.fderiv]
  change Complex.exp (angle k n p) • ((v 3) • ((generator k n (p 3)).mulVec (w (p 3)))) +
    ((Complex.exp (angle k n p)*angle k n v) • w (p 3)) = _
  simp only [tangent,normal,term,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,matrixAction_apply,generator,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.mulVec_smul,
    smul_add,smul_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem branch_profile_ode (k : ℕ) (n : Lattice) (w : ℝ→Vec)
    (prop : ∀ {y b : ℝ}, y∈band → b∈band → y<b → w y= -(branch false k n y b).mulVec (w b))
    {y : ℝ} (hy : y∈band) : HasDerivAt w ((generator k n y).mulVec (w y)) y := by
  obtain ⟨b,hyb,hb4⟩ := exists_between hy.2
  have hb : b∈band := ⟨hy.1.trans hyb,hb4⟩
  let A := fun t => branch false k n t b
  let v := w b
  have hd : HasDerivAt (fun t => (A t).mulVec v) (((generator k n y)*(A y)).mulVec v) y := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [A,Matrix.mulVec,dotProduct] using HasDerivAt.sum (u:=Finset.univ) (fun j _ => (branch_deriv false k n hy.1 b i j).mul_const (v j))
  rw [prop hy hb hyb,Matrix.mulVec_neg,Matrix.mulVec_mulVec]
  apply hd.neg.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hy.1 hyb] with z hz
  exact prop ⟨hz.1,hz.2.trans hb4⟩ hb hz.2

end Input3InteriorSmooth
