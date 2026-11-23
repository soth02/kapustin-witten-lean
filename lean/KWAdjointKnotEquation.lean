import Input2KnotPhysicalCriterion

open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 Input2ActualGammaL2Isometry998 MeasureTheory Set Filter Input2KnotRecovery
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace KWAdjointCurvature

theorem interval_equation (d : Data) (hs : ScalarData d) (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (k : Fin 2)
    (ρ : ℝ) (hr : 0<ρ) (a : Euc3→Cflat) (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hR : tsupport φ⊆Ioo 0 ρ)
    (hA : tsupport (fun n : Sphere3=>a (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2}) :
    let c := KWTargetApproximation.center d k
    let P := polar c ρ hr
    let t : (KWHx644.T_d d hs.1).domain := polarTensorPhysicalDomain c ρ hr a ha φ hp hc hR hA
    let U := P (u:Phys)
    let D := fun R=>⟪P (KWHx644.T_d d hs.1 t) R,U R⟫_ℂ
    let F := fun R=>⟪P (t:Phys) R,P ((Input2ActualDomain.core d hs.1).adjoint u) R⟫_ℂ
    IntegrableOn D (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧ (∫ R in Ioo 0 ρ,D R)=∫ R in Ioo 0 ρ,F R := by
  intro c P t U D F
  have h := unrestricted d hs.1 c ρ hr a ha φ hp hc hR hA u
  obtain ⟨ht,hTt,_,_⟩ := Input2PolarTensorGraphProfiles265.polar_tensor_graph_profiles d hs.1 c ρ hr a ha φ hp hc hR hA
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) _ _).integrableOn, (L2.integrable_inner (𝕜:=ℂ) _ _).integrableOn,?_⟩
  exact (local_inner c ρ hr _ _).trans ((polar_integral c ρ hr hTt EventuallyEq.rfl h.1).trans
    (h.2.2.1.trans ((polar_integral c ρ hr ht EventuallyEq.rfl h.2.1).symm.trans (local_inner c ρ hr _ _).symm)))

theorem core_weak (d : Data) (hs : ScalarData d) (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (k : Fin 2)
    (ρ : ℝ) (hr : 0<ρ) (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hR : tsupport φ⊆Ioo 0 ρ)
    (f : Euc3→CValue) (hf : ContDiff ℝ ∞ f) (hA : tsupport (fun n : Sphere3=>f (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2})
    (w b : Ang) (hw : (w : Sphere3→CValue)=ᵐ[sigma] fun n=>f (n:Euc3)) (hb : (b : Sphere3→CValue)=ᵐ[sigma] modelAction f)
    (m : ℝ→Ang) (hm : ∀ R∈Ioo 0 ρ, (m R : Sphere3→CValue)=ᵐ[sigma] fun n=>remainderOp d k R n (colour k (w n))) :
    let U := polar (KWTargetApproximation.center d k) ρ hr (u:Phys)
    let L := fun R=>⟪coreLeft k φ w b m R,U R⟫_ℂ
    let F := fun R=>⟪φ R • twist k w,(polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u)) R⟫_ℂ
    IntegrableOn L (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧ (∫ R in Ioo 0 ρ,L R)=∫ R in Ioo 0 ρ,F R := by
  intro U L F
  let c := KWTargetApproximation.center d k
  let P := polar c ρ hr
  let a := flatTest k f
  have ha := flat_smooth k hf
  have hA' : tsupport (fun n : Sphere3=>a (n:Euc3))⊆_ := (flat_support k f).le.trans hA
  let t := polarTensorPhysicalDomain c ρ hr a ha φ hp hc hR hA'
  obtain ⟨hD,hF,eq⟩ := KWAdjointCurvature.interval_equation d hs u k ρ hr a ha φ hp hc hR hA'
  obtain ⟨h1,h2⟩ := polar_test_laws d hs c ρ hr a ha φ hp hc hR hA'
  have eD : (fun R=>⟪P (KWHx644.T_d d hs.1 t) R,U R⟫_ℂ)=ᵐ[volume.restrict (Ioo 0 ρ)] L := by
    filter_upwards [ae_restrict_of_ae h2,ae_restrict_mem measurableSet_Ioo] with R h2 hR'
    apply congrArg (fun v : Ang=>⟪v,U R⟫_ℂ)
    apply Lp.ext
    filter_upwards [h2,left_ae k φ w b m R,hm R hR',hw,hb] with n h2 h3 h4 h5 h6
    exact h2.trans ((true_core_action d k hR' n hf φ).trans (by simpa only [h4,h5,h6] using h3.symm))
  have eF : (fun R=>⟪P (t:Phys) R,(polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u)) R⟫_ℂ)=ᵐ[volume.restrict (Ioo 0 ρ)] F := by
    filter_upwards [ae_restrict_of_ae h1,ae_restrict_mem measurableSet_Ioo] with R h1 hR'
    apply congrArg (fun v : Ang=>⟪v,(polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u)) R⟫_ℂ)
    apply Lp.ext
    filter_upwards [h1,right_ae k φ w R,hw] with n h1 h2 h3
    exact h1.trans (by simpa only [tensorProfile,if_pos (show 0<R ∧ R<ρ from hR'),flat_value,a,h3] using h2.symm)
  exact ⟨hD.congr eD,hF.congr eF,(integral_congr_ae eD).symm.trans (eq.trans (integral_congr_ae eF))⟩


end KWAdjointCurvature
