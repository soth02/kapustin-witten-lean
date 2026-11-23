import Input2KnotTensorCoreAction
open KWSzaHtail258 KWTargetApproximation KWPairPrincipal314 Input2PolarTensorCore946 Input2ActualRadialClifford268
open Input2ActualAngularPrincipal268 Input2OrdinaryPhaseAlgebra139 Input2PolarTensorGraphProfiles265 Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def flatMap (k : Fin 2) : CValue ≃ₗᵢ[ℂ] Cflat := (colour k).trans packing.symm

noncomputable def flatTest (k : Fin 2) (f : Euc3→CValue) : Euc3→Cflat := fun x => flatMap k (f x)

theorem flat_smooth (k : Fin 2) {f : Euc3→CValue} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flatTest k f) :=
  ((flatMap k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hf

theorem flat_support (k : Fin 2) (f : Euc3→CValue) :
    tsupport (fun n : Sphere3 => flatTest k f (n:Euc3))=tsupport (fun n : Sphere3=>f (n:Euc3)) := by
  apply congrArg closure; ext n
  exact not_congr ((flatMap k).map_eq_zero_iff)

theorem flat_value (k : Fin 2) (f : Euc3→CValue) (x : Euc3) :
    pack (flatTest k f x) = colour k (f x) := by rw [pack_eq];exact packing.apply_symm_apply _

theorem flat_jet (k : Fin 2) {f : Euc3→CValue} (hf : ContDiff ℝ ∞ f) (n : Sphere3) (e : Euc3) :
    packedJet (flatTest k f) n e=colour k (fderiv ℝ f (n:Euc3) e) := by
  let A := (flatMap k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h : HasFDerivAt (flatTest k f) (A.comp (fderiv ℝ f (n:Euc3))) (n:Euc3) :=
    A.hasFDerivAt.comp _ ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt)
  rw [packedJet_apply,h.fderiv,pack_eq]
  change packing (packing.symm (colour k (fderiv ℝ f (n:Euc3) e))) = _
  exact packing.apply_symm_apply _

theorem colour_tangent (k : Fin 2) (n : Sphere3) (j : Fin 3) (v : CValue) :
    tangentialC (n:Euc3) j (colour k v)=colour k (tangentialC (n:Euc3) j v) := by
  simp only [tangentialC,map_sub,map_neg,map_smul]
  rw [show principal j (colour k v)=colour k (principal j v) from principal_R ..]
  rw [show colour k (radialGamma (n:Euc3) (principal j v)) = radialGamma (n:Euc3) (colour k (principal j v)) from fibre_commutes ..]

noncomputable def modelAction (f : Euc3→CValue) (n : Sphere3) :=
  angJet n (charge n 0) (f (n:Euc3)) (fderiv ℝ f (n:Euc3))

theorem flat_action (k : Fin 2) {f : Euc3→CValue} (hf : ContDiff ℝ ∞ f) (n : Sphere3) :
    angJet n (charge n k) (pack (flatTest k f (n:Euc3))) (packedJet (flatTest k f) n)
       = colour k (modelAction f n) := by
  simp only [modelAction,angJet,flat_value,flat_jet k hf,charge_conjugate,colour_tangent,map_sub,map_sum]
  rw [show colour k (radialGamma (n:Euc3) (charge n 0 (f (n:Euc3)))) = _ from fibre_commutes ..]
  rfl

theorem true_core_action (d : Data) (k : Fin 2) {ρ R : ℝ} (hR : R∈Ioo 0 ρ) (n : Sphere3)
    {f : Euc3→CValue} (hf : ContDiff ℝ ∞ f) (φ : ℝ→ℂ) :
    actionProfile d (KWTargetApproximation.center d k) ρ (flatTest k f) φ (R,n)=
      radialGamma (n:Euc3) (deriv φ R • colour k (f (n:Euc3))+
        (φ R/(R:ℂ)) • colour k (modelAction f n))+
      (φ R/(R:ℂ)) • remainderOp d k R n (colour k (f (n:Euc3))) := by
  have H := core_action d k ρ R hR n (flatTest k f) φ
  dsimp only at H
  rw [flat_action k hf,flat_value] at H
  exact H

end Input2KnotRecovery
