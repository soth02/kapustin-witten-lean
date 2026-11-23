import A3CompletedDifference
import A3EnergyCarrier

/-! The bounded perturbation on the literal completed energy carrier.
Uniqueness means uniqueness of this linear extension, not KW solutions. -/
noncomputable section
namespace KWA3CarrierDifference
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWCoreEnergyFinite KWA3EnergyCarrier KWA3OutputL2
open KWWeightedAugmentedSource KWA1IntegralBound KWA3CompletedDifference
open MeasureTheory Set Filter
open scoped Topology

def CoreRestriction (d:Data) (s:Amplitude) (nu:ℝ)
    (T:EnergyCarrier nu→L[ℝ]OutputL2) : Prop :=
  ∀u:Correction, ∀hu:KWA2CoreSobolev.Core u,
    RepresentsOutput (weightedOutput nu (operatorDifference d s u))
      (T (coreElement nu u hu))

theorem restriction_unique (d:Data) (s:Amplitude) (nu:ℝ)
    (T S:EnergyCarrier nu→L[ℝ]OutputL2)
    (hT:CoreRestriction d s nu T) (hS:CoreRestriction d s nu S) : T=S := by
  apply extension_unique nu T S
  intro u hu
  exact Lp.ext ((hT u hu).trans (hS u hu).symm)

/-- Constants and the closed amplitude radius are chosen before every
amplitude and every nonnegative weight exponent. The actual core values
uniquely determine the operator on the original completed energy space. -/
theorem completed_carrier_difference (d:Data) (hd:ValidData d)
    (hI:KWTargetScalarImport.I0 d) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ∀nu:ℝ,0≤nu → ∃T:EnergyCarrier nu→L[ℝ]OutputL2,
        ‖T‖≤(5*(K*(1+nu)))*amplitudeSize s ∧ CoreRestriction d s nu T ∧
        ∀S:EnergyCarrier nu→L[ℝ]OutputL2,CoreRestriction d s nu S → S=T := by
  obtain ⟨K,hK,r,hr,h⟩:=completed_difference d hd hI
  refine ⟨K,hK,r,hr,?_⟩
  intro s hs nu hnu
  obtain ⟨T,hT,hrep,_⟩:=h s hs nu hnu
  let S:=T.comp (carrierInclusion nu)
  have hS:CoreRestriction d s nu S:=fun u hu=>hrep u hu
  refine ⟨S,?_,hS,fun R hR=>restriction_unique d s nu R S hR hS⟩
  have ha:0≤amplitudeSize s:=by unfold amplitudeSize;positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  calc
    _≤‖T‖*‖(carrierInclusion nu) X‖:=T.le_opNorm _
    _≤((5*(K*(1+nu)))*amplitudeSize s)*‖X‖:=by
      rw [inclusion_apply,←carrier_norm]
      exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)

/-- Every actual core approximation of X has perturbation outputs
converging to the same L2 value. This is operator extension uniqueness,
not an assertion that the nonlinear residual converges to zero. -/
theorem core_outputs_converge (d:Data) (s:Amplitude) (nu:ℝ)
    (T:EnergyCarrier nu→L[ℝ]OutputL2) (hT:CoreRestriction d s nu T)
    (X:EnergyCarrier nu) (u:ℕ→Correction) (hu:∀n,KWA2CoreSobolev.Core (u n))
    (hlim:Tendsto (fun n=>coreElement nu (u n) (hu n)) atTop (𝓝 X)) :
    (∀n,RepresentsOutput (weightedOutput nu (operatorDifference d s (u n)))
      (T (coreElement nu (u n) (hu n)))) ∧
    Tendsto (fun n=>T (coreElement nu (u n) (hu n))) atTop (𝓝 (T X)) :=
  ⟨fun n=>hT (u n) (hu n),T.continuous.continuousAt.tendsto.comp hlim⟩

end KWA3CarrierDifference
