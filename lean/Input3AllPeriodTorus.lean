import Input3AllPeriodPhysical
import SeamOpen286
import Mathlib.Analysis.Calculus.LineDeriv.Basic

open Set KWTargetPerturbation KWMW268 GmOffDiagSym159 Input3SeparatedKernel CubeOrthogonality1160
open MWLitLprimePhysicalLinearMap772
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

noncomputable def horizontal (p : Point) : Space := fun j => p j.castSucc
def coverField (k : ℕ) (n : Lattice) (s : ℝ) (v : Fin 24) (p : Point) : KWFmu370.St :=
  readColumn v (wave k n (horizontal p) (p 3) s)

theorem horizontal_axis (p : Point) (j : Fin 3) (t : ℝ) :
    horizontal (p+t • (Pi.single j.castSucc (1:ℝ) : Point)) = horizontal p + Pi.single j t := by
  ext u
  by_cases h : u=j
  · subst u;simp [horizontal]
  · have h' : u.castSucc ≠ j.castSucc := fun e => h (Fin.castSucc_inj.mp e)
    simp [horizontal,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']

theorem height_axis (p : Point) (j : Fin 3) (t : ℝ) :
    (p+t • (Pi.single j.castSucc (1:ℝ) : Point)) 3=p 3 := by
  have h : (3:Fin 4) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp [Pi.single_apply,h,h.symm]

theorem horizontal_vertical (p : Point) (t : ℝ) :
    horizontal (p+t • (Pi.single (3:Fin 4) (1:ℝ) : Point)) = horizontal p := by
  ext j
  have h : j.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last j
  simp [horizontal,Pi.single_apply,h,h.symm]

theorem cover_differentiable (k : ℕ) (n : Lattice) (v : Fin 24) {p : Point} {s : ℝ}
    (hy : 0<p 3) (hne : p 3≠s) : DifferentiableAt ℝ (coverField k n s v) p := by
  have ph : DifferentiableAt ℝ (fun z : Point => phase (a k) n (horizontal z)) p := by
    have hcast (j : Fin 3) : DifferentiableAt ℝ (fun z : Point => (z j.castSucc : ℂ)) p :=
      Complex.ofRealCLM.differentiableAt.comp p (differentiableAt_apply j.castSucc p)
    unfold phase horizontal
    fun_prop (disch := first | apply hcast | assumption)
  let U : (Fin 24→ℝ) →L[ℝ] KWFmu370.St := KWXprimeU0.flat.symm.toLinearMap.toContinuousLinearMap
  have bb (u : Fin 24) : DifferentiableAt ℝ (fun z : Point => joined k n (z 3) s u v) p :=
    (joined_deriv k n hy hne u v).differentiableAt.comp (f:=fun z : Point => z 3) p
      (differentiableAt_apply (3:Fin 4) p)
  have cc (u : Fin 24) : DifferentiableAt ℝ (fun z : Point => wave k n (horizontal z) (z 3) s u v) p := ph.mul (bb u)
  have cr : DifferentiableAt ℝ (fun z : Point => fun u => (wave k n (horizontal z) (z 3) s u v).re) p := by
    apply differentiableAt_pi.mpr;intro u
    exact Complex.reCLM.differentiableAt.comp (f:=fun z : Point => wave k n (horizontal z) (z 3) s u v) p (cc u)
  exact U.differentiableAt.comp (f:=fun z : Point => fun u => (wave k n (horizontal z) (z 3) s u v).re) p cr

theorem horizontal_slot (k : ℕ) (n : Lattice) (v : Fin 24) {p : Point} {s : ℝ} (hy : 0<p 3) (hne : p 3≠s) (j : Fin 3) :
    fderiv ℝ (coverField k n s v) p (Pi.single j.castSucc 1) =
      deriv (fun t => readColumn v (wave k n (horizontal p+Pi.single j t) (p 3) s)) 0 := by
  rw [←(cover_differentiable k n v hy hne).lineDeriv_eq_fderiv]
  simp only [lineDeriv,coverField,horizontal_axis,height_axis]

theorem vertical_slot (k : ℕ) (n : Lattice) (v : Fin 24) {p : Point} {s : ℝ} (hy : 0<p 3) (hne : p 3≠s) :
    fderiv ℝ (coverField k n s v) p (Pi.single 3 1) =
      deriv (fun t => readColumn v (wave k n (horizontal p) t s)) (p 3) := by
  rw [←(cover_differentiable k n v hy hne).lineDeriv_eq_fderiv]
  simp only [lineDeriv,coverField,horizontal_vertical,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  let f := fun t => readColumn v (wave k n (horizontal p) t s)
  have h := read_vertical k n (horizontal p) hy hne v
  have ht : HasDerivAt (fun t : ℝ => p 3+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add _
  have e := h.scomp_of_eq 0 ht (add_zero _).symm
  simpa only [Function.comp_def,one_smul,h.deriv] using e.deriv

theorem torus_equation (k : ℕ) (n : Lattice) (v : Fin 24) (s : ℝ) {p : Point} (hp : p∈Q0box k) (hne : p 3≠s) :
    let U := T268 k (torusState k n s v)
    Jop ((∑ j : Fin 4, Mop j (fderiv ℝ U p (Pi.single j 1))) + (p 3)⁻¹ • B1op (U p)) = 0 := by
  intro U
  have germ : U =ᶠ[𝓝 p] coverField k n s v := by
    filter_upwards [(KWMW268Open286.Q0box_open k).mem_nhds hp] with q hq using torus_field k n s v q hq
  rw [germ.fderiv_eq,germ.eq_of_nhds,Fin.sum_univ_castSucc]
  simp only [show Fin.last 3=(3:Fin 4) from rfl,horizontal_slot k n v hp.2.1 hne,vertical_slot k n v hp.2.1 hne]
  exact real_equation k n (horizontal p) hp.2.1 hne v

end Input3AllPeriod
