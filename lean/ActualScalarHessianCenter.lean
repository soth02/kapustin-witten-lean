import ScalarHessianUniformIntegral
import ScalarHessianSourceLocalization
import NewtonApproximateIdentity

/-! Actual center Hessian estimate on the original083 cube. The universal
constant precedes the scalar field, source and bounds. No analytic supplier
is assumed. This is not the two-point Holder conclusion of full Schauder. -/
noncomputable section
set_option autoImplicit false
namespace KWActualScalarHessianCenter
open KWA3ScalarRescaleDefs KWScalarHessianConsumer
open KWA3ScalarForcingHolder (scalarBall)
open KWNewtonKernel (regularizedMass newtonMass newton_mass_positive)
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

theorem smooth_localized_center (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (D B : ℝ) (hD : 0≤D) (hB : 0≤B)
    (hvalueChi : ∀z,|chi z|≤D)
    (hG : ∀z i,|spatialDeriv chi z i|≤B)
    (hH : ∀z i j,|hessian chi z i j|≤B)
    (f : Spatial→ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (A F : ℝ) (hA : 0≤A) (hF : 0≤F)
    (hvalue : ∀z∈tsupport chi,|f z|≤A)
    (hsource : |laplacian f 0|≤F)
    (hholder : ∀z∈ball (0:Spatial) (3/16),
      |laplacian f z-laplacian f 0|≤F*‖z‖^(1/3:ℝ)) (i j : Fin 3) :
    |hessian f 0 i j|≤(centerIntegralConstant chi D B/newtonMass)*(A+F) := by
  have hsm := hc.mul hf
  have hcompact := scalar_localized_compact chi f hcc
  have hg := derivative_smooth _ (derivative_smooth _ hsm i) j
  have hgc := derivative_compact _ (derivative_smooth _ hsm i)
    (derivative_compact _ hsm hcompact i) j
  have ht := KWNewtonKernel.regularized_center_identity
    (fun z=>hessian (fun w=>chi w*f w) z i j) hg.continuous hgc
  have hb : |newtonMass*hessian (fun w=>chi w*f w) 0 i j|≤
      centerIntegralConstant chi D B*(A+F) := by
    apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with epsilon he
    exact regularized_hessian_bound chi hc hcc hs ho D B hD hB hvalueChi hG hH
      f hf A F hA hF hvalue hsource hholder epsilon he j i
  rw [localized_hessian_recovery chi f ho i j,abs_mul,abs_of_pos newton_mass_positive] at hb
  calc
    _ ≤ (centerIntegralConstant chi D B*(A+F))/newtonMass :=
      (le_div_iff₀ newton_mass_positive).mpr (by simpa only [mul_comm] using hb)
    _ = _ := by ring

/-- The exact original083 local hypotheses imply a center estimate for the
actual coordinate Hessian. The given smooth scalar is not constructed here;
neither full scalar Schauder nor any inverse or KW existence is concluded. -/
theorem actual_scalar_center_hessian :
    ∃ C : ℝ,0≤C ∧ ∀ f : Spatial→ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall →
      ∀ g : Spatial→ℝ,(∀z∈scalarBall,laplacian f z=g z) →
      ∀ A F : ℝ,0≤A → 0≤F →
      (∀z∈scalarBall,|f z|≤A) →
      (∀z∈scalarBall,|g z|≤F) →
      (∀z∈scalarBall,∀w∈scalarBall,|g z-g w|≤F*(dist z w)^(1/3:ℝ)) →
      ‖hessian f 0‖≤C*(A+F) := by
  obtain ⟨chi,psi,hc,hcc,hcs,hc1,hp,hpc,hps,hp1⟩ := exists_scalar_cutoffs
  obtain ⟨D,hD,hDb⟩ := KWNewtonKernel.compact_test_bound chi hc.continuous hcc
  obtain ⟨B,hB,hG,hH⟩ := cutoff_jet_bound chi hc hcc
  let C := centerIntegralConstant chi D B/newtonMass
  have hC : 0≤C := div_nonneg (center_integral_constant_nonneg chi D B hD hB)
    newton_mass_positive.le
  refine ⟨C,hC,?_⟩
  intro f hf g hPDE A F hA hF hValue hSource hHolder
  obtain ⟨hsm,_hcompact,_hls,_heq,_hPDE,hv,hh,hs,hr⟩ :=
    scalar_source_localization chi psi hp hpc hps hp1 hcs f g hf hPDE A F
      hValue hSource hHolder
  have hbound (i j : Fin 3) : |hessian f 0 i j|≤C*(A+F) := by
    rw [←hr i j]
    exact smooth_localized_center chi hc hcc hcs hc1 D B hD hB hDb hG hH
      (fun z=>psi z*f z) hsm A F hA hF hv hs hh i j
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (add_nonneg hA hF))).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (add_nonneg hA hF))).mpr
  intro j
  exact hbound i j

end KWActualScalarHessianCenter
