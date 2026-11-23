import Input1Case3Rows
import Input1StepARelC7066
import Input1StepAModelDiff066
import Input1QuotientPotential
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBOperator Input1Case3Rows Input1Case2Quotient
open Input1Case2Calculus Input1StepAModelDiff066
namespace Input1Case3Curvature
def take : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3))
theorem A_diff (q : Space) (hq : 0 < q 2) (j : Fin 3) : DifferentiableAt ℝ (A j) q :=
  take.differentiableAt.comp q (modelConnection_differentiableAt q hq j)
theorem alpha_diff (q : Space) (hq : 0 < q 2) : DifferentiableAt ℝ alpha q :=
  take.differentiableAt.comp q (modelHiggs_differentiableAt q hq 2)

theorem curvature (q : Space) (hq : 0 < q 2) :
    D 2 alpha q - (D 0 (A 1) q - D 1 (A 0) q) = 2 * (‖phi q‖^2 : ℝ) := by
  have calcD (f : Space → Space) (i : Fin 3) (hd : DifferentiableAt ℝ f q) :
      D i (fun x => take (f x)) q = take (modelPartial f q i) := by
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (sigma i)) (take.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  change D 2 (fun x => take (modelHiggs x 2)) q -
    (D 0 (fun x => take (modelConnection x 1)) q - D 1 (fun x => take (modelConnection x 0)) q) = _
  rw [calcD _ _ (modelHiggs_differentiableAt q hq 2),calcD _ _ (modelConnection_differentiableAt q hq 1),
    calcD _ _ (modelConnection_differentiableAt q hq 0),Input1QuotientPotential.phi_sq]
  have ht (a b : Space) : take (taubesBracket a b) = ((-2 * (a 0*b 1 - a 1*b 0) : ℝ) : ℂ) := rfl
  have hz (i : Fin 3) (s : Fin 3) (hs : s=0 ∨ s=1) : modelConnection q i s = 0 := by
    rw [connection_axis q i]; rcases hs with rfl|rfl <;> rfl
  have hc (i j : Fin 3) : take (taubesBracket (modelConnection q i) (modelConnection q j)) = 0 := by
    rw [ht,hz i 0 (Or.inl rfl),hz i 1 (Or.inr rfl)]; simp
  have hh : take (taubesBracket (modelConnection q 2) (modelHiggs q 2)) = 0 := by
    rw [ht,hz 2 0 (Or.inl rfl),hz 2 1 (Or.inr rfl)]; simp
  have hrot := (higgs_components q).2.1
  have h0 : modelHiggs q 1 0 = -(modelHiggs q 0 1) := by rw [hrot]; rfl
  have h1 : modelHiggs q 1 1 = modelHiggs q 0 0 := by rw [hrot]; rfl
  have t := congrArg take (Input1StepARelC7066.relation_c7 q hq)
  simp only [modelHiggsDeriv,modelCurvature,map_add,map_sub,hc,hh,add_zero,ht,h0,h1] at t
  push_cast at t ⊢
  linear_combination t

end Input1Case3Curvature
