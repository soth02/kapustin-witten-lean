import Input2ComplexSpatialHardy
import Input2PolarHardyTransport
open MeasureTheory Set KWSzaHtail258 KWSeamm280 KWTargetApproximation KWMinimumTarget
open Input2PolarTensorCore946 Input2PolarNullTransport925 Input2PolarTensorGraphProfiles265 Input2KnotRecovery
open scoped ContDiff ENNReal
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

/-- Transfer the original guarded spatial estimate to separated tensors, including the
actual nonlinear potential and the unnormalized polar measure. -/
theorem tensor_hardy (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ C : ℝ, 0≤C ∧ ∀ (c ρ : ℝ) (_hρ : 0<ρ) (a : Euc3→Cflat) (_ha : ContDiff ℝ ∞ a)
      (φ : ℝ→ℂ) (_hφ : ContDiff ℝ ∞ φ) (_hc : HasCompactSupport φ) (_hr : tsupport φ⊆Ioo 0 ρ)
      (_hu : tsupport (fun n : Sphere3=>a (n:Euc3))⊆{n:Sphere3|0<(n:Euc3) 2}),
      (∫ p : ℝ×Sphere3, ‖φ p.1/(p.1:ℂ)‖^2*‖((p.2:Euc3) 2)⁻¹ • pack (a (p.2:Euc3))‖^2 ∂ν) ≤
      C^2*(∫ p, ‖actionProfile d c ρ a φ p‖^2 ∂ν) := by
  obtain ⟨C,hC,H⟩ := spatial_hardy d hd hs
  refine ⟨C,hC,fun c ρ hρ a ha φ hφ hc hr hu=>?_⟩
  let g := packedTensor c a φ
  have ht := polar_tensor_test603 c ρ hρ a ha φ hφ hc hr hu
  obtain ⟨hw,hineq⟩ := H g ht
  have hsp := tensor_support_ball c ρ hρ a φ hc hr
  have hw0 (x : X3) (hx : x∉ball c ρ) : (x 2)⁻¹ • g x=0 :=
    by rw [show g x=0 from Function.nmem_support.mp fun h=>hx (hsp (subset_tsupport _ h)),smul_zero]
  have ha0 (x : X3) (hx : x∉ball c ρ) : KWHx608.action603 d g x=0 :=
    KWHx608.action_zero_off_support d _ _ fun h=>hx (hsp h)
  let u := polarTensorTestSpace c ρ hρ a ha φ hφ hc hr hu
  let t := polarTensorPhysicalDomain c ρ hρ a ha φ hφ hc hr hu
  have rep : ((KWHx644.T_d d hs.1 t):X3→CValue)=ᵐ[muX] KWHx608.action603 d g := KWHx644.T_d_rep d hs.1 u
  have ha' : MemLp (KWHx608.action603 d g) 2 muX := (Lp.memLp _).ae_eq rep
  rw [←supported_norm c ρ hρ hw hw0,←supported_norm c ρ hρ ha' ha0] at hineq
  simpa only [g,weighted_profile c ρ a φ hr,norm_smul,mul_pow,
    profile_action603_packedTensor_apply d c ρ hρ a ha φ hφ hc hr hu] using hineq

end Input2AngularGraph
