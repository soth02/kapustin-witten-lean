import Input1Case2Equation
import Input1QuotientPotential
import Input1PuncturedEnergy
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepAProjection
open Input1Case2Quotient Input1Case2Calculus Input1Case2Gauge Input1CapExtension
open Input1UpperGraphGeometry1547 Input1StepBOperator
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace Input1Case2Embedding

noncomputable def embed : ℂ →L[ℝ] V :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0,2) 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single (1,2) 1)
def G (psi : Space → V) (x : Space) : V := embed (quotient psi x)

theorem coords (a : ℂ) (r : Fin 8) (j : Fin 3) : embed a (r,j) =
    (if (r,j) = (0,2) then a.re else 0) + (if (r,j) = (1,2) then a.im else 0) := by
  by_cases h0 : (r,j) = (0,2) <;> by_cases h1 : (r,j) = (1,2) <;>
    simp [embed, EuclideanSpace.single_apply, h0, h1, eq_comm] at *

theorem norm_embed (a : ℂ) : ‖embed a‖ = ‖a‖ := by
  have h : ‖embed a‖^2 = ‖a‖^2 := by
    change ‖(a.re • EuclideanSpace.single ((0 : Fin 8),(2 : Fin 3)) (1:ℝ)) +
      (a.im • EuclideanSpace.single ((1 : Fin 8),(2 : Fin 3)) (1:ℝ))‖^2 = ‖a‖^2
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,Complex.sq_norm,Complex.normSq_apply]
    simp [norm_smul,Real.norm_eq_abs,sq_abs,EuclideanSpace.single_apply]
    ring
  nlinarith [norm_nonneg (embed a),norm_nonneg a]

theorem nz (x : Space) (hx : x ∈ domain) : horizontal x ≠ 0 := by
  intro he
  have x0 := congrArg Complex.re he
  have x1 := congrArg Complex.im he
  simp [Input1Case2Quotient.horizontal] at x0 x1
  have hr := hx.2
  simp [rho,x0,x1] at hr

theorem domain_near (q : Space) (hq : q ∈ domain) : domain ∈ 𝓝 q :=
  inter_mem ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hq.1)
    ((rho_smooth q hq.1).continuousAt (Ioi_mem_nhds hq.2))

theorem smooth (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2}) :
    ContDiffOn ℝ ∞ (G psi) domain := by
  intro x hx
  exact (embed.contDiff.contDiffAt.comp x (Input1Case2Equation.smooth_at psi x
    (hs.contDiffAt ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hx.1)) (nz x hx))).contDiffWithinAt

private theorem col0 (a : ℂ) (r : Fin 8) : embed a (r,0) = 0 := by simp [coords,Prod.mk.injEq]
private theorem col1 (a : ℂ) (r : Fin 8) : embed a (r,1) = 0 := by simp [coords,Prod.mk.injEq]

theorem connection_zero (q : Space) (a : ℂ) (j : Fin 3) : diagonalAd (modelConnection q j) (embed a) = 0 := by
  rw [connection_axis q j]
  ext ⟨r,i⟩
  fin_cases i
  · exact (axis_ad0 _ _ r).trans (by simp [col1])
  · exact (axis_ad1 _ _ r).trans (by simp [col0])
  · exact (axis_ad2 _ _ r).trans (by simp)

theorem model_action (q : Space) (a : ℂ) : Input1QuotientPotential.potential q (embed a) =
    embed ((8 * ‖phi q‖^2 : ℝ) • a) := by
  rw [map_smul]
  ext ⟨r,j⟩
  change Input1QuotientPotential.potential q (embed a) (r,j) = (8*‖phi q‖^2) * embed a (r,j)
  obtain ⟨h0,h1,h2⟩ := Input1QuotientPotential.diagonal q (embed a) r
  fin_cases j
  · exact h0.trans (by simp [col0])
  · exact h1.trans (by simp [col1])
  · exact h2

private theorem nabla_embed (f : Space → ℂ) (x : Space) (hd : DifferentiableAt ℝ f x) (j : Fin 3) :
    nablaCartesian (fun y => embed (f y)) x j = embed (D j f x) := by
  simp only [nablaCartesian,connection_zero,add_zero]
  exact congrArg (fun L : Space →L[ℝ] V => L (sigma j)) (embed.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

theorem equation (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0) (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    Input1PuncturedEnergy.CartesianEquation (G psi) := by
  let u := quotient psi
  have smoothU (y : Space) (hy : y ∈ domain) : ContDiffAt ℝ ∞ u y := Input1Case2Equation.smooth_at psi y
    (hs.contDiffAt ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hy.1)) (nz y hy)
  intro q hq
  have hg (j : Fin 3) : (fun y => nablaCartesian (G psi) y j) =ᶠ[𝓝 q] fun y => embed (D j u y) := by
    filter_upwards [domain_near q hq] with y hy
    exact nabla_embed u y ((smoothU y hy).differentiableAt (by simp)) j
  have twice (j : Fin 3) : nablaCartesian (fun y => nablaCartesian (G psi) y j) q j =
      embed (D j (D j u) q) := by
    have eqG : nablaCartesian (fun y => nablaCartesian (G psi) y j) q j =
        nablaCartesian (fun y => embed (D j u y)) q j := by
      change fderiv ℝ (fun y => nablaCartesian (G psi) y j) q (sigma j) + _ =
        fderiv ℝ (fun y => embed (D j u y)) q (sigma j) + _
      rw [(hg j).fderiv_eq, (hg j).self_of_nhds]
    rw [eqG]
    exact nabla_embed _ _ (((smoothU q hq).fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ u) q).clm_apply
      contDiffAt_const |>.differentiableAt (by simp)) _
  change _ = Input1QuotientPotential.potential q (embed (u q))
  simp only [twice,← map_sum,model_action]
  apply congrArg embed
  have he := Input1Case2Equation.residual psi hs hXi hP q hq.1 (nz q hq)
  change lap u q = _
  rw [Complex.real_smul,Complex.sq_norm]
  push_cast
  linear_combination -he

end Input1Case2Embedding
#print axioms Input1Case2Embedding.norm_embed
#print axioms Input1Case2Embedding.equation
