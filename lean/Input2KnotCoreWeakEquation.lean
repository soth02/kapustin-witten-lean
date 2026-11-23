import Input2KnotChargedTests
import Input2KnotIntervalEquation
open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 Input2ActualGammaL2Isometry998 MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def twist (k : Fin 2) := angularRotation (phaseSign k) (sign_sq k)

theorem twist_ae (k : Fin 2) (v : Ang) :
    (twist k v : Sphere3→CValue)=ᵐ[sigma] fun n => colour k (v n) := angularMap_ae .. 

noncomputable def commonGamma : Ang→L[ℂ]Ang := gammaL2Equiv998.toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def coreLeft (k : Fin 2) (φ : ℝ→ℂ) (w b : Ang) (m : ℝ→Ang) (R : ℝ) : Ang :=
  commonGamma (deriv φ R • twist k w+(φ R/(R:ℂ)) • twist k b)+(φ R/(R:ℂ)) • m R

theorem left_ae (k : Fin 2) (φ : ℝ→ℂ) (w b : Ang) (m : ℝ→Ang) (R : ℝ) :
    (coreLeft k φ w b m R : Sphere3→CValue)=ᵐ[sigma] fun n =>
      Input2ActualRadialClifford268.radialGamma (n:Euc3)
        (deriv φ R • colour k (w n) + (φ R/(R:ℂ)) • colour k (b n))+(φ R/(R:ℂ)) • (m R n) := by
  let x := deriv φ R • twist k w
  let y := (φ R/(R:ℂ)) • twist k b
  let A : Ang := commonGamma (x+y)
  let B := (φ R/(R:ℂ)) • m R
  filter_upwards [Lp.coeFn_add A B,coeFn_gammaL2Fun998 (x+y),Lp.coeFn_add x y,
    Lp.coeFn_smul (deriv φ R) (twist k w),Lp.coeFn_smul (φ R/(R:ℂ)) (twist k b),
    Lp.coeFn_smul (φ R/(R:ℂ)) (m R),twist_ae k w,twist_ae k b] with n h1 h2 h3 h4 h5 h6 h7 h8
  change (A+B) n=_
  rw [h1];change A n+B n=_
  change A n = _ at h2
  change x n = _ at h4
  change y n = _ at h5
  change B n = _ at h6
  rw [h2];simp only [gammaRep998,h3,Pi.add_apply,h4,h5,h6,Pi.smul_apply,h7,h8]

theorem right_ae (k : Fin 2) (φ : ℝ→ℂ) (w : Ang) (R : ℝ) :
    (φ R • twist k w : Ang)=ᵐ[sigma] fun n => φ R • colour k (w n) := by
  filter_upwards [Lp.coeFn_smul (φ R) (twist k w),twist_ae k w] with n h hw
  rw [h]; simp only [Pi.smul_apply,hw]

/-- The two integrable angular pairings for every genuine represented core pair.
The remainder readout is the angular class of the original physical difference at each radius. -/
theorem core_weak (d : Data) (hs : ScalarData d) (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (he : (Input2ActualDomain.core d hs.1).adjoint u=Complex.I • (u:Phys)) (k : Fin 2)
    (ρ : ℝ) (hr : 0<ρ) (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hR : tsupport φ⊆Ioo 0 ρ)
    (f : Euc3→CValue) (hf : ContDiff ℝ ∞ f) (hA : tsupport (fun n : Sphere3=>f (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2})
    (w b : Ang) (hw : (w : Sphere3→CValue)=ᵐ[sigma] fun n=>f (n:Euc3)) (hb : (b : Sphere3→CValue)=ᵐ[sigma] modelAction f)
    (m : ℝ→Ang) (hm : ∀ R∈Ioo 0 ρ, (m R : Sphere3→CValue)=ᵐ[sigma] fun n=>remainderOp d k R n (colour k (w n))) :
    let U := polar (KWTargetApproximation.center d k) ρ hr (u:Phys)
    let L := fun R=>⟪coreLeft k φ w b m R,U R⟫_ℂ
    let F := fun R=>⟪φ R • twist k w,Complex.I • U R⟫_ℂ
    IntegrableOn L (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧ (∫ R in Ioo 0 ρ,L R)=∫ R in Ioo 0 ρ,F R := by
  intro U L F
  let c := KWTargetApproximation.center d k
  let P := polar c ρ hr
  let a := flatTest k f
  have ha := flat_smooth k hf
  have hA' : tsupport (fun n : Sphere3=>a (n:Euc3))⊆_ := (flat_support k f).le.trans hA
  let t := polarTensorPhysicalDomain c ρ hr a ha φ hp hc hR hA'
  obtain ⟨hD,hF,eq⟩ := interval_equation d hs u he k ρ hr a ha φ hp hc hR hA'
  obtain ⟨h1,h2⟩ := polar_test_laws d hs c ρ hr a ha φ hp hc hR hA'
  have eD : (fun R=>⟪P (KWHx644.T_d d hs.1 t) R,U R⟫_ℂ)=ᵐ[volume.restrict (Ioo 0 ρ)] L := by
    filter_upwards [ae_restrict_of_ae h2,ae_restrict_mem measurableSet_Ioo] with R h2 hR'
    apply congrArg (fun v : Ang=>⟪v,U R⟫_ℂ)
    apply Lp.ext
    filter_upwards [h2,left_ae k φ w b m R,hm R hR',hw,hb] with n h2 h3 h4 h5 h6
    exact h2.trans ((true_core_action d k hR' n hf φ).trans (by simpa only [h4,h5,h6] using h3.symm))
  have eF : (fun R=>⟪P (t:Phys) R,Complex.I • U R⟫_ℂ)=ᵐ[volume.restrict (Ioo 0 ρ)] F := by
    filter_upwards [ae_restrict_of_ae h1,ae_restrict_mem measurableSet_Ioo] with R h1 hR'
    apply congrArg (fun v : Ang=>⟪v,Complex.I • U R⟫_ℂ)
    apply Lp.ext
    filter_upwards [h1,right_ae k φ w R,hw] with n h1 h2 h3
    exact h1.trans (by simpa only [tensorProfile,if_pos (show 0<R ∧ R<ρ from hR'),flat_value,a,h3] using h2.symm)
  exact ⟨hD.congr eD,hF.congr eF,(integral_congr_ae eD).symm.trans (eq.trans (integral_congr_ae eF))⟩

end Input2KnotRecovery
