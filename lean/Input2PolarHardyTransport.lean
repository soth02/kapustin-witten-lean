import Input2KnotChargedTests
import Input2UnrestrictedKnotPolar
import Input2CanonicalAmbientRadial229
open MeasureTheory Set KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946 Input2PolarNullTransport925
open Input2PolarTensorGraphProfiles265 Input2KnotRecovery
open scoped ContDiff ENNReal
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

abbrev ν := (volume : Measure ℝ).prod sigma
def ball (c ρ : ℝ) := {x : X3 | 0<(x 0-c)^2+x 1^2+x 2^2 ∧ (x 0-c)^2+x 1^2+x 2^2<ρ^2}

theorem supported_norm (c ρ : ℝ) (hρ : 0<ρ) {g : X3→CValue} (hg : MemLp g 2 muX)
    (hs : ∀ x, x∉ball c ρ→g x=0) :
    (∫ p, ‖profile c ρ g p‖^2 ∂ν) = ∫ x, ‖g x‖^2 ∂muX := by
  obtain ⟨J,_,hJ⟩ := Input2AmbientPolarProduct243.exists_complex_product_polar_map c ρ hρ
  let G := hg.toLp g
  have eq : (J G:ℝ×Sphere3→CValue)=ᵐ[ν] profile c ρ g :=
    (hJ G).1.trans (profile_congr c ρ hρ _ _ hg.coeFn_toLp)
  have h1 : (∫ p, ‖profile c ρ g p‖^2 ∂ν) = ‖J G‖^2 := by
    rw [Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [eq] with p h using by rw [h]
  rw [h1,(hJ G).2.2]
  change (∫ x in ball c ρ,‖G x‖^2 ∂muX) = _
  rw [show (∫ x in ball c ρ,‖G x‖^2 ∂muX) = ∫ x in ball c ρ,‖g x‖^2 ∂muX from
    integral_congr_ae ((ae_restrict_of_ae hg.coeFn_toLp).mono (fun x h => by simp only [G,h]))]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp only [hs x hx,norm_zero,zero_pow (by decide : 2≠0)]

theorem weighted_profile (c ρ : ℝ) (a : Euc3→Cflat) (φ : ℝ→ℂ)
    (hR : tsupport φ⊆Ioo 0 ρ) (p : ℝ×Sphere3) :
    profile c ρ (fun x=>(x 2)⁻¹ • packedTensor c a φ x) p =
      (φ p.1/(p.1:ℂ)) • (((p.2:Euc3) 2)⁻¹ • pack (a (p.2:Euc3))) := by
  by_cases h : 0<p.1 ∧ p.1<ρ
  · have hq := profile_packedTensor_apply c ρ a φ p
    simp only [profile,if_pos h] at hq ⊢
    rw [smul_comm p.1, hq,smul_comm _ (φ p.1)]
    have hei : polarPoint c p 2=p.1*(p.2:Euc3) 2 := by simp [polarPoint]
    simp only [hei,mul_inv_rev,real_smul_eq_complex_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    congr 1
    ring
  · have hφ : φ p.1=0 := Function.nmem_support.mp fun z => h (hR (subset_tsupport _ z))
    simp only [profile,if_neg h,hφ,zero_div,zero_smul]

end Input2AngularGraph
