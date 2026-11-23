import Input2DefectPolarEquation
import MassTransport1544
open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery
abbrev Ang := Lp CValue 2 sigma
abbrev Rad := Lp Ang 2 (volume : Measure ℝ)
abbrev Phys := Carrier muX
noncomputable def polar (c ρ : ℝ) (hρ : 0<ρ) : Phys→L[ℂ]Rad :=
  (Input2CommonAmbientPolar243.exists_common_ambient_polar_map c ρ hρ).choose

theorem polar_law (c ρ : ℝ) (hρ : 0<ρ) (g : Phys) :
    ∀ᵐ R : ℝ, (polar c ρ hρ g R : Sphere3→CValue)=ᵐ[sigma] (fun n=>profile c ρ (g:X3→CValue) (R,n)) :=
  (Input2CommonAmbientPolar243.exists_common_ambient_polar_map c ρ hρ).choose_spec.1 g

theorem radial_mass (c ρ : ℝ) (hρ : 0<ρ) (g : Phys) (hfin :
    (∫⁻ R in Ioo 0 (ρ/2), ENNReal.ofReal (‖polar c ρ hρ g R‖^2/R))<⊤) :
    Input2ActualDomain.KnotMass c ρ g :=
  (MassTransport1544.finite_mass_transport c ρ hρ (polar c ρ hρ) (polar_law c ρ hρ) g hfin).1

theorem polar_integral {f g : Phys} {F G : ℝ×Sphere3→CValue} (c ρ : ℝ) (hρ : 0<ρ)
    (hF : profile c ρ (f:X3→CValue)=ᵐ[sourceMeasure] F) (hG : profile c ρ (g:X3→CValue)=ᵐ[sourceMeasure] G)
    (hint : Integrable (fun p=>⟪F p,G p⟫_ℂ) sourceMeasure) :
    (∫ R,⟪polar c ρ hρ f R,polar c ρ hρ g R⟫_ℂ) = ∫ p,⟪F p,G p⟫_ℂ ∂sourceMeasure := by
  dsimp only [sourceMeasure] at hint ⊢
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [polar_law c ρ hρ f,polar_law c ρ hρ g,Measure.ae_ae_of_ae_prod hF,Measure.ae_ae_of_ae_prod hG] with R h1 h2 h3 h4
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h1.trans h3,h2.trans h4] with n h1 h2
  rw [h1,h2]

theorem polar_test_laws (d : Data) (hs : ScalarData d) (c ρ : ℝ) (hρ : 0<ρ) (a : Euc3→Cflat)
    (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hR : tsupport φ⊆Ioo 0 ρ)
    (hA : tsupport (fun n : Sphere3=>a (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2}) :
    let t : (KWHx644.T_d d hs.1).domain := polarTensorPhysicalDomain c ρ hρ a ha φ hφ hc hR hA
    (∀ᵐ R : ℝ, (polar c ρ hρ (t:Phys) R : Sphere3→CValue)=ᵐ[sigma] (fun n=>tensorProfile ρ a φ (R,n))) ∧
    (∀ᵐ R : ℝ, (polar c ρ hρ (KWHx644.T_d d hs.1 t) R : Sphere3→CValue)=ᵐ[sigma] (fun n=>actionProfile d c ρ a φ (R,n))) := by
  intro t
  obtain ⟨ht,hTt,_,_⟩ := Input2PolarTensorGraphProfiles265.polar_tensor_graph_profiles d hs.1 c ρ hρ a ha φ hφ hc hR hA
  constructor
  · filter_upwards [polar_law c ρ hρ (t:Phys),Measure.ae_ae_of_ae_prod ht] with R h1 h2 using h1.trans h2
  · filter_upwards [polar_law c ρ hρ (KWHx644.T_d d hs.1 t),Measure.ae_ae_of_ae_prod hTt] with R h1 h2 using h1.trans h2

/-- The Bochner radial equation supplied by the actual +i defect, for every original physical angular
test. The angular input and its physical action are identified by polar_test_laws. -/
theorem bochner_defect (d : Data) (hs : ScalarData d) (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (he : (Input2ActualDomain.core d hs.1).adjoint u=Complex.I • (u:Phys)) (k : Fin 2)
    (ρ : ℝ) (hr : 0<ρ) (a : Euc3→Cflat) (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hR : tsupport φ⊆Ioo 0 ρ)
    (hA : tsupport (fun n : Sphere3=>a (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2}) :
    let c := KWTargetApproximation.center d k
    let P := polar c ρ hr
    let t : (KWHx644.T_d d hs.1).domain := polarTensorPhysicalDomain c ρ hr a ha φ hp hc hR hA
    let U := P (u:Phys)
    let D := fun R=>⟪P (KWHx644.T_d d hs.1 t) R,U R⟫_ℂ
    let F := fun R=>⟪P (t:Phys) R,U R⟫_ℂ
    MemLp U 2 volume ∧ Integrable D volume ∧ Integrable F volume ∧
      (∫ R,D R)=Complex.I*(∫ R,F R) := by
  intro c P t U D F
  obtain ⟨hD,hF,h⟩ := defect_polar d hs u he k ρ hr a ha φ hp hc hR hA
  obtain ⟨ht,hTt,_,_⟩ := Input2PolarTensorGraphProfiles265.polar_tensor_graph_profiles d hs.1 c ρ hr a ha φ hp hc hR hA
  exact ⟨Lp.memLp U,L2.integrable_inner (𝕜:=ℂ) _ _,L2.integrable_inner (𝕜:=ℂ) _ _,
    (polar_integral c ρ hr hTt EventuallyEq.rfl hD).trans (h.trans (congrArg _ (polar_integral c ρ hr ht EventuallyEq.rfl hF).symm))⟩

end Input2KnotRecovery
