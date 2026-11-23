import A3GraphInverse
import Mathlib.Analysis.SpecificLimits.Normed

/-! Small bounded perturbations of the output of a graph inverse.
The graph domain is preserved; no total forward operator is introduced. -/
noncomputable section
namespace KWA3GraphPerturbation

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem inverse_one_add (T:F→L[ℝ]F) (hT:‖T‖≤(1/2:ℝ)) :
    ∃P:F→L[ℝ]F, ‖P‖≤2 ∧
      (∀y,P y+T (P y)=y) ∧ (∀y,P (y+T y)=y) := by
  have hn:‖-T‖<1:=by rw [norm_neg]; linarith
  let Q:(F→L[ℝ]F)ˣ:=Units.oneSub (-T) hn
  let P:F→L[ℝ]F:=↑Q⁻¹
  have hleft (y:F):P y+T (P y)=y:=by
    have h:=congrArg (fun A:F→L[ℝ]F=>A y) Q.val_inv
    simpa [Q,P,Units.oneSub,ContinuousLinearMap.mul_apply] using h
  have hright (y:F):P (y+T y)=y:=by
    have h:=congrArg (fun A:F→L[ℝ]F=>A y) Q.inv_val
    simpa [Q,P,Units.oneSub,ContinuousLinearMap.mul_apply] using h
  refine ⟨P,?_,hleft,hright⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  have hp:P y=y-T (P y):=eq_sub_iff_add_eq.mpr (hleft y)
  have ht:‖T (P y)‖≤(1/2:ℝ)*‖P y‖:=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hh:‖P y‖≤‖y‖+‖T (P y)‖:=by
    calc
      ‖P y‖=‖y-T (P y)‖:=congrArg norm hp
      _≤‖y‖+‖T (P y)‖:=norm_sub_le _ _
  linarith

/-- A small output perturbation of a graph inverse remains invertible on
the same graph domain, with the explicit doubled bound. -/
theorem perturbed_inverse_exists (G:Submodule ℝ (E×F)) (R:F→L[ℝ]E)
    (C:ℝ) (hC:0≤C) (hbound:‖R‖≤C)
    (hR:∀y,(R y,y)∈G) (hunique:∀x y,(x,y)∈G→x=R y)
    (B:E→L[ℝ]F) (hsmall:‖B‖*C≤(1/2:ℝ)) :
    ∃Rb:F→L[ℝ]E, ‖Rb‖≤2*C ∧ (∀y,(Rb y,y-B (Rb y))∈G) ∧
      (∀x y,(x,y-B x)∈G→x=Rb y) := by
  have hBR:‖B.comp R‖≤(1/2:ℝ):=
    (ContinuousLinearMap.opNorm_comp_le B R).trans
      ((mul_le_mul_of_nonneg_left hbound (norm_nonneg B)).trans hsmall)
  obtain ⟨P,hP,hl,hr⟩:=inverse_one_add (B.comp R) hBR
  let Rb:F→L[ℝ]E:=R.comp P
  have heq (y:F):y-B (Rb y)=P y:=by
    have hh:=hl y
    change P y+B (Rb y)=y at hh
    exact (eq_sub_iff_add_eq.mpr hh).symm
  refine ⟨Rb,?_,?_,?_⟩
  · calc
      ‖Rb‖≤‖R‖*‖P‖:=ContinuousLinearMap.opNorm_comp_le R P
      _≤C*2:=mul_le_mul hbound hP (norm_nonneg _) hC
      _=2*C:=by ring
  · intro y
    rw [heq]
    exact hR (P y)
  · intro x y hxy
    have hx:=hunique x (y-B x) hxy
    have hy:(y-B x)+(B.comp R) (y-B x)=y:=by
      simp only [ContinuousLinearMap.comp_apply,←hx]
      abel
    have hp:P y=y-B x:=by
      calc
        P y=P ((y-B x)+(B.comp R) (y-B x)):=congrArg P hy.symm
        _=y-B x:=hr (y-B x)
    change x=R (P y)
    rw [hp]
    exact hx

end KWA3GraphPerturbation
