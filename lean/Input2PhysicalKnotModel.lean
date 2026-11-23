import Input2UnrestrictedKnotPolar
import KnotJetAssembly
open KWStaticKWAlgebra KWStaticKWReconstruction KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open Input2PolarTensorCore946 (Euc3 Sphere3)
open Set
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

theorem physical_model_gradient (d : Data) (ha : 0<d.a) (j : Fin 2) (p : Point)
    (hp : p∈halfSpace) (k : Fin 3) :
    gradient (knotScalar d j) k p =
      (![ (p 1-center d j)/(distance d j p)^2,
        p 2/(distance d j p)^2,1/p 3+p 3/(distance d j p)^2] : Fin 3→ℝ) k := by
  have hr : 0<distance d j p := by
    have h : 0<p 3 := hp
    unfold distance;positivity
  have hn := ne_of_gt hr
  have hy : p 3≠0 := ne_of_gt hp
  have hc : |2*center d j|≠0 := by
    fin_cases j <;> simp [KWTargetApproximation.center,abs_ne_zero] <;> positivity
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 := Real.sq_sqrt (by positivity)
  have hcoord (axis : Fin 4) : HasDerivAt (fun t:ℝ=>Function.update p k.succ t axis)
      (if axis=k.succ then 1 else 0) (p k.succ) := by
    by_cases hh : axis=k.succ
    · subst axis; simpa using hasDerivAt_id (p k.succ)
    · simpa [Function.update_of_ne hh,hh] using hasDerivAt_const (p k.succ) (p axis)
  have hrad := ((((hcoord 1).sub_const (center d j)).pow 2).add
    ((hcoord 2).pow 2)).add ((hcoord 3).pow 2)
  have hrad' := hrad.sqrt (by
    have he : Function.update p k.succ (p k.succ)=p := Function.update_eq_self _ _
    rw [he]
    nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)] :
    (Function.update p k.succ (p k.succ) 1-center d j)^2+
      (Function.update p k.succ (p k.succ) 2)^2+(Function.update p k.succ (p k.succ) 3)^2≠0)
  have hprod := ((hcoord 3).const_mul |2*center d j|).mul hrad'
  have hlog := hprod.log (by simpa [Function.update_eq_self,distance] using mul_ne_zero (mul_ne_zero hc hy) hn)
  change deriv (fun t=>knotScalar d j (Function.update p k.succ t)) (p k.succ)=_
  convert hlog.deriv using 1
  fin_cases k <;> simp [Function.update_eq_self,distance]
  all_goals simp only [←hs,Real.sqrt_sq hr.le]
  all_goals field_simp [hc,hy,hn]
  all_goals ring


noncomputable def phaseSign (k : Fin 2) : ℝ := if k=0 then 1 else -1

theorem phase_center (d : Data) (hd : 0<d.a) (k : Fin 2) :
    2*center d k=|2*center d k| * phaseSign k := by
  fin_cases k <;> simp [KWTargetApproximation.center,phaseSign,abs_mul,abs_of_pos hd]

theorem angular_hemisphere (n : Sphere3) (hn : 0<(n:Euc3) 2) : (fun j=>(n:Euc3) j)∈hemisphere := by
  refine ⟨?_,hn⟩
  have e : ‖(n:Euc3)‖^2=1 := by simp
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun j _=>sq_nonneg _)] at e
  simpa only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] using e

/-- Exact evaluation of the original 4-by-3 physical coefficient pairs on both signed knots.
Multiplying by the true radius gives the same charge-one block, with its signed plane
coordinates at the second root. -/
theorem scaled_model_fields (d : Data) (ha : 0<d.a) (k : Fin 2) (R : ℝ) (hR : 0<R)
    (n : Sphere3) (hn : 0<(n:Euc3) 2) :
    let w : Fin 3→ℝ := fun j=>(n:Euc3) j
    let p := knotPoint d k R (0,w)
    let g := ![w 0,w 1,(w 2)⁻¹+w 2]
    R • correctionValue (knotModel d k) p =
      (staticA g,staticPhi (w 2)⁻¹ (phaseSign k*w 0) (phaseSign k*w 1) g) := by
  intro w p g
  have hrad : distance d k p=R := KWKnotJetAssembly.knot_point_radius d k R (0,w) hR (angular_hemisphere n hn)
  have hp : p∈halfSpace := mul_pos hR hn
  have cpos : 0 < |2*center d k| := by fin_cases k <;> simp [KWTargetApproximation.center,abs_of_pos ha] <;> positivity
  have h0 : p 1=center d k+R*w 0 := rfl
  have h1 : p 2=R*w 1 := rfl
  have h2 : p 3=R*w 2 := rfl
  have hn' : w 2≠0 := hn.ne'
  have gr (j : Fin 3) : R*gradient (knotScalar d k) j p=g j := by
    rw [physical_model_gradient d ha k p hp j,hrad,h0,h1,h2]
    fin_cases j <;> simp [g] <;> field_simp [hR.ne',hn'] <;> ring
  have hx : Real.exp (-knotScalar d k p)=(|2*center d k| *(R*w 2)*R)⁻¹ := by
    rw [knotScalar,hrad,h2,Real.exp_neg,Real.exp_log (mul_pos (mul_pos cpos (mul_pos hR hn)) hR)]
  have hparts (v : ℝ) : R*(Real.exp (-knotScalar d k p)*(2*center d k*(R*v)))=(w 2)⁻¹*(phaseSign k*v) := by
    rw [hx]
    have hsg := phase_center d ha k
    nth_rw 2 [hsg]
    field_simp [cpos.ne',hR.ne',hn'];ring
  have hreal : R*(Real.exp (-knotScalar d k p)*knotReal d k p)=(w 2)⁻¹*(phaseSign k*w 0) := by
    simpa only [knotReal,h0,add_sub_cancel_left] using hparts (w 0)
  have himag : R*(Real.exp (-knotScalar d k p)*knotImag d k p)=(w 2)⁻¹*(phaseSign k*w 1) := by
    simpa only [knotImag,h1] using hparts (w 1)
  apply Prod.ext <;> funext j l <;> fin_cases j <;> fin_cases l <;>
    simp [Prod.smul_fst,Prod.smul_snd,correctionValue,knotModel,connection,higgs,
      KWStaticKWDerivatives.reconstructedA,KWStaticKWDerivatives.reconstructedPhi,staticA,staticPhi,
      Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Pi.zero_apply,mul_zero,neg_mul,mul_neg,gr,hreal,himag]

end Input2KnotRecovery
