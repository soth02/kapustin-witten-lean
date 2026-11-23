import Input2ChargedKnotRemainder
import Input2KnotRadialJet
import Input2KnotAngularRotation
import Input2KnotColourAction
open Input2OrdinaryPhaseAlgebra139 Input2PolarTensorCore946 Input2ActualRadialClifford268
open Input2ActualAngularPrincipal268 Input2PolarTensorGraphProfiles265 Input2ChargeOnePotentialClifford269
open KWSzaHtail258 KWPairPrincipal314 KWSeamm280 KWTargetApproximation Set
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def packing : Cflat ≃ₗᵢ[ℂ] CValue :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finProdFinEquiv : Fin 8×Fin 3 ≃ Fin 24)).symm
theorem pack_eq (v : Cflat) : pack v=packing v := by
  ext rk
  obtain ⟨r,k⟩ := rk
  fin_cases r <;> fin_cases k <;> rfl

noncomputable def packedJet (a : Euc3→Cflat) (n : Sphere3) : Euc3→L[ℝ]CValue :=
  (packing.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp (fderiv ℝ a (n:Euc3))

theorem packedJet_apply (a : Euc3→Cflat) (n : Sphere3) (t : Euc3) :
    packedJet a n t=pack (fderiv ℝ a (n:Euc3) t) := (pack_eq _).symm

theorem sign_sq (k : Fin 2) : phaseSign k^2=1 := by fin_cases k <;> norm_num [phaseSign]

noncomputable def colour (k : Fin 2) := fibreRotation (phaseSign k) (sign_sq k)
theorem charge_conjugate (k : Fin 2) (n : Sphere3) (v : CValue) :
    charge n k (colour k v)=colour k (charge n 0 v) := by
  simp only [charge_eq,show phaseSign 0=1 by rfl,one_mul]
  exact charge_rotation (phaseSign k) (sign_sq k) _ _ _ _ _ _

noncomputable def remainderOp (d : Data) (k : Fin 2) (R : ℝ) (n : Sphere3) :=
  R • actualOp d (polarMap (KWTargetApproximation.center d k) (R,n))-charge n k

/-- Exact weak test action, with the radial scaling and the original physical potential
visible on both roots. No assumption on the data, field or radius other than the
positive test interval is required for the identity. -/
theorem core_action (d : Data) (k : Fin 2) (ρ R : ℝ) (hR : R∈Ioo 0 ρ) (n : Sphere3)
    (a : Euc3→Cflat) (φ : ℝ→ℂ) :
    let v := pack (a (n:Euc3))
    let J := packedJet a n
    let b := angJet n (charge n k) v J
    actionProfile d (KWTargetApproximation.center d k) ρ a φ (R,n) =
      radialGamma (n:Euc3) (deriv φ R • v+(φ R / (R:ℂ)) • b)
        + (φ R/(R:ℂ)) • remainderOp d k R n v := by
  intro v J b
  let x := polarMap (KWTargetApproximation.center d k) (R,n)
  let γ := radialGamma (n:Euc3)
  let α := φ R/(R:ℂ)
  have hγ : γ b=tangentialJet n J - γ v + charge n k v := gamma_angJet .. 
  have ha : α*R=φ R := div_mul_cancel₀ _ (by exact_mod_cast hR.1.ne')
  have e : actionProfile d (KWTargetApproximation.center d k) ρ a φ (R,n) =
      deriv φ R • γ v + α • (tangentialJet n J-γ v) + φ R • actualOp d x v := by
    simp only [actionProfile,if_pos (show 0<R ∧ R<ρ from hR),tangentialJet,J,packedJet_apply]
    rfl
  rw [e,radialGamma_add,radialGamma_smul,radialGamma_smul]
  change _=deriv φ R • γ v+α • γ b+α • (R • actualOp d x v-charge n k v)
  rw [hγ,smul_add,smul_sub,smul_sub,real_smul_eq_complex_smul,smul_smul,ha]
  abel
end Input2KnotRecovery
