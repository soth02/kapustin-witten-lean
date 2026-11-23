import Input1ConeHReg
import Input1ConeCompactIBP
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1ConeHReg MeasureTheory Set
open scoped ContDiff Topology
namespace Input1ConeHReg

theorem compact_residual (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ nativeOpen) (u : Space → V) (hu : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ u x) :
    (∑ j : Fin 3, ∫ x in tsupport φ, (fderiv ℝ φ x (sigma j)) • coeff j (u x)) =
      (∫ x in tsupport φ, φ x • zeroth x (u x)) - ∫ x in tsupport φ, φ x • Xi2 u x := by
  let K := tsupport φ
  let D (j : Fin 3) (x : Space) := coeff j (fderiv ℝ u x (sigma j))
  have uc : ContinuousOn u K := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have principal (j : Fin 3) : IntegrableOn (fun x => φ x • D j x) K volume := by
    apply ContinuousOn.integrableOn_compact hc
    apply hφ.continuous.continuousOn.smul
    apply (coeff j).continuous.comp_continuousOn
    intro x hx
    exact (((hu x hx).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have pot : IntegrableOn (fun x => φ x • zeroth x (u x)) K volume :=
    (hφ.continuous.continuousOn.smul ((zeroth_smooth.continuousOn.mono hs).clm_apply uc)).integrableOn_compact hc
  have ibp (j : Fin 3) :
      (∫ x in K, fderiv ℝ φ x (sigma j) • coeff j (u x)) = -(∫ x in K, φ x • D j x) := by
    have h := Input1ConeWeakLift.compact_ibp φ hφ hc (fun x => coeff j (u x))
      (fun x hx => (coeff j).contDiff.contDiffAt.comp x (hu x hx)) (sigma j)
    refine h.trans (congrArg Neg.neg ?_)
    apply setIntegral_congr_fun (isClosed_tsupport φ).measurableSet
    intro x hx
    apply congrArg (fun w : V => φ x • w)
    exact congrArg (fun L : Space →L[ℝ] V => L (sigma j))
      ((coeff j).hasFDerivAt.comp x ((hu x hx).differentiableAt (by simp)).hasFDerivAt).fderiv
  have rhs (x : Space) : φ x • Xi2 u x =
      (∑ j : Fin 3, φ x • D j x) + φ x • zeroth x (u x) := by rw [original,smul_add,Finset.smul_sum]
  change (∑ j : Fin 3, ∫ x in K, (fderiv ℝ φ x (sigma j)) • coeff j (u x)) =
    (∫ x in K, φ x • zeroth x (u x)) - ∫ x in K, φ x • Xi2 u x
  simp_rw [ibp,rhs]
  rw [integral_add (integrable_finset_sum _ (fun j _ => principal j)) pot,integral_finset_sum _ (fun j _ => principal j),
    Finset.sum_neg_distrib]
  abel

end Input1ConeHReg
