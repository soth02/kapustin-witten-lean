import Input2PhysicalDefectModes
open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

theorem polar_outside (c ρ : ℝ) (hr : 0<ρ) (w : Phys) :
    ∀ᵐ R : ℝ, R∉Ioo 0 ρ → polar c ρ hr w R=0 := by
  filter_upwards [polar_law c ρ hr w] with R h hx
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero (E:=CValue) (p:=2) (μ:=sigma)] with n hn hz
  simp only [hn,hz,profile,if_neg (show ¬(0<R ∧ R<ρ) from hx),Pi.zero_apply]

theorem local_inner (c ρ : ℝ) (hr : 0<ρ) (v w : Phys) :
    ∫ R in Ioo 0 ρ,⟪polar c ρ hr v R,polar c ρ hr w R⟫_ℂ = ∫ R,⟪polar c ρ hr v R,polar c ρ hr w R⟫_ℂ := by
  rw [←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [polar_outside c ρ hr v] with R h
  by_cases hm : R∈Ioo 0 ρ
  · exact indicator_of_mem hm ..
  · rw [indicator_of_not_mem hm,h hm,inner_zero_left]

theorem interval_equation (d : Data) (hs : ScalarData d) (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (he : (Input2ActualDomain.core d hs.1).adjoint u=Complex.I • (u:Phys)) (k : Fin 2)
    (ρ : ℝ) (hr : 0<ρ) (a : Euc3→Cflat) (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hR : tsupport φ⊆Ioo 0 ρ)
    (hA : tsupport (fun n : Sphere3=>a (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2}) :
    let c := KWTargetApproximation.center d k
    let P := polar c ρ hr
    let t : (KWHx644.T_d d hs.1).domain := polarTensorPhysicalDomain c ρ hr a ha φ hp hc hR hA
    let U := P (u:Phys)
    let D := fun R=>⟪P (KWHx644.T_d d hs.1 t) R,U R⟫_ℂ
    let F := fun R=>⟪P (t:Phys) R,Complex.I • U R⟫_ℂ
    IntegrableOn D (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧ (∫ R in Ioo 0 ρ,D R)=∫ R in Ioo 0 ρ,F R := by
  intro c P t U D F
  obtain ⟨_,hD,hF,eq⟩ := bochner_defect d hs u he k ρ hr a ha φ hp hc hR hA
  have eff : F=fun R=>Complex.I * ⟪P (t:Phys) R,U R⟫_ℂ := by funext R;exact inner_smul_right .. 
  rw [eff]
  refine ⟨hD.integrableOn,(hF.const_mul _).integrableOn,?_⟩
  rw [integral_const_mul]
  exact (local_inner c ρ hr _ _).trans (eq.trans (congrArg _ (local_inner c ρ hr _ _).symm))

end Input2KnotRecovery
