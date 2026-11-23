import Input1Case3Curvature
import Input1Case3First
import Input1Case2Embedding
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1Case2Calculus Input1CapExtension
open Input1StepBOperator Input1Case3Rows
open scoped ContDiff InnerProductSpace RealInnerProductSpace
namespace Input1Case3Physical

def embed : ℂ →L[ℝ] V :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0,0) 1) -
    Complex.imCLM.smulRight (EuclideanSpace.single (0,1) 1)
def G (psi : Space → V) (x : Space) : V := embed (qfun psi x)
private theorem distinct : (0 : Fin 8 × Fin 3) ≠ (0,1) := by decide

theorem coords (a : ℂ) (r : Fin 8) (j : Fin 3) : embed a (r,j) =
    (if (r,j) = (0,0) then a.re else 0) - (if (r,j) = (0,1) then a.im else 0) := by
  by_cases h0 : (r,j) = (0,0) <;> by_cases h1 : (r,j) = (0,1) <;>
    simp [embed, EuclideanSpace.single_apply, h0, h1, eq_comm] at *

theorem norm_embed (a : ℂ) : ‖embed a‖ = ‖a‖ := by
  have h : ‖embed a‖^2 = ‖a‖^2 := by
    change ‖(a.re • EuclideanSpace.single ((0 : Fin 8),(0 : Fin 3)) (1:ℝ)) -
      (a.im • EuclideanSpace.single ((0 : Fin 8),(1 : Fin 3)) (1:ℝ))‖^2 = ‖a‖^2
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,Complex.sq_norm,Complex.normSq_apply]
    simp [norm_smul,Real.norm_eq_abs,sq_abs,EuclideanSpace.single_apply,distinct]
    ring
  nlinarith [norm_nonneg (embed a),norm_nonneg a]

theorem connection (q : Space) (j : Fin 3) (a : ℂ) :
    diagonalAd (modelConnection q j) (embed a) = embed (coeff j q * a) := by
  rw [connection_axis q j]
  ext ⟨r,k⟩
  fin_cases k <;> by_cases hr : r = 0 <;>
    simp [axis_ad0,axis_ad1,axis_ad2,coords,coeff,A,hr,Complex.mul_re,Complex.mul_im,distinct] <;> ring

theorem model_action (q : Space) (a : ℂ) : Input1QuotientPotential.potential q (embed a) =
    embed ((4*alpha q^2 + 4*(‖Input1Case2Quotient.phi q‖^2:ℝ)) * a) := by
  ext ⟨r,j⟩
  obtain ⟨h0,h1,h2⟩ := Input1QuotientPotential.diagonal q (embed a) r
  fin_cases j
  · apply h0.trans; by_cases hr : r = 0 <;>
      simp [coords,alpha,hr,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two,distinct]
  · apply h1.trans; by_cases hr : r = 0 <;>
      simp [coords,alpha,hr,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two,distinct]
  · apply h2.trans; by_cases hr : r = 0 <;>
    simp [coords,alpha,hr,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      pow_two,distinct]

theorem nabla_embed (f : Space → ℂ) (x : Space) (hd : DifferentiableAt ℝ f x) (j : Fin 3) :
    nablaCartesian (fun y => embed (f y)) x j = embed (cov j f x) := by
  simp only [nablaCartesian,cov,map_add,connection]
  congr 1
  exact congrArg (fun L : Space →L[ℝ] V => L (sigma j)) (embed.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

end Input1Case3Physical
