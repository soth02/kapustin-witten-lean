import A3PhysicalEnergyBound

set_option autoImplicit false
noncomputable section
namespace KWA3PhysicalEnergyDomain
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWTargetBoundary KWA3RotationPhysical KWA3GaugeActualFirstJets
open KWA3StaticCommutator KWA3OrdinaryParametrix
open KWA3PhysicalEnergyBound KWA3LocalizedNormalizedEnergy Set
open scoped ContDiff

/-- Literal084 ordinary-domain data, now from the target's aligned energy.
No physical or localized finite-energy hypothesis is left in the consumer. -/
theorem small_localized_domain_from_aligned (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀K : Set BoundaryPoint,IsCompact K → K ⊆ physicalOrdinary d s →
      ∀chi : Point → ℝ,ContDiff ℝ (∞ : WithTop ℕ∞) chi →
      tsupport chi ⊆ {p | boundaryPoint p∈K ∧ p 3≤1} →
      ∀v : Correction,SmoothCorrection v → FiniteEnergy (alignedCorrection d s v) →
      ∀Ω : Set Point,SupportedInHalfSpace Ω chi →
      ∀lambda : ℝ,lambda≤1/2 →
        OrdinaryDomainData Ω lambda (scalarMultiply chi (normalizeCorrection d s v)) := by
  obtain ⟨r,hr,hE⟩ := small_physical_finiteEnergy d hd
  obtain ⟨t,ht,hdom⟩ := small_localized_normalized_domain d hd
  refine ⟨min r t,lt_min hr ht,?_⟩
  intro s hs K hK hKU chi hc hsup v hv hA Ω hΩ lambda hlambda
  exact hdom s (hs.trans_le (min_le_right _ _)) K hK hKU chi hc hsup v hv
    (hE s (hs.trans_le (min_le_left _ _)) v hv hA) Ω hΩ lambda hlambda

end KWA3PhysicalEnergyDomain
