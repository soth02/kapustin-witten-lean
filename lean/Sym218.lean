import Bridges171
import A3EnergyIdentity

/-!
# CORE-SYM-H-C3-Lean (job core-sym-h-c3-lean-218)

`hSYM` of `KWCoreLowerBoundBridges171.minimum_kw_target_of_deep` (Bridges171.lean:229), proved on the
actual objects: `KWCoreLowerBoundTyped161.cross` (Typed161.lean:69) is the packed-inner form of the
roadmap-062 pairing integral, which vanishes by `KWA3EnergyIdentity.actual_cross_integral_zero`
(A3EnergyIdentity.lean:73; principal part `KWA3PrincipalCross.principal_cross_integral`, potential part
`KWA3PotentialCross.potential_cross_zero`, split `KWA3EnergyIdentity.transverse_potential_principal`).
Only `ScalarSmooth` (the first conjunct of `KWMinimumTarget.ScalarData`) and `Core` are used;
`ValidData` is carried for the consumer's binder form only.
-/

noncomputable section
namespace KWCoreSymHC3Lean218

/-- The packed-inner cross integral of Typed161 equals the roadmap-062 pairing integral. -/
theorem cross_eq_pairing_integral (d : KWTargetApproximation.Data) (u : KWTargetPerturbation.Correction) :
    KWCoreLowerBoundTyped161.cross d u =
      ∫ p, KWA3TransverseSymmetry.pairing (KWA3StaticTimeSplit.timeDerivative u p)
        (KWA3StaticTimeSplit.transverseAt d u p) ∂KWTargetEnergy.halfSpaceMeasure := by
  unfold KWCoreLowerBoundTyped161.cross
  simp_rw [KWA3TransverseSymmetry.packed_inner]

/-- **Primary.** The literal `hSYM` premise type of Bridges171.lean:229. -/
theorem hSYM_actual (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∀ u : KWTargetPerturbation.Correction, KWA2CoreSobolev.Core u →
        KWCoreLowerBoundTyped161.cross d u = 0 := by
  intro _hd hs u hu
  rw [cross_eq_pairing_integral]
  exact KWA3EnergyIdentity.actual_cross_integral_zero d hs.1 u hu

/-- Consumer re-export: `minimum_kw_target_of_deep` with `hSYM` discharged. -/
theorem minimum_kw_target_of_deep_noSYM (d : KWTargetApproximation.Data)
    (hBound : ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∃ C : ℝ, KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (hROOT : ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : KWE3JetCarrier121.E3, ‖X‖ ≤ c * ‖KWCoreLowerBoundTyped161.Hact d C hB X‖)
    (hannihilator : ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : KWMinimumTarget.MinimumKWTarget d :=
  KWCoreLowerBoundBridges171.minimum_kw_target_of_deep d hBound (hSYM_actual d) hROOT h088
    hannihilator hORD

end KWCoreSymHC3Lean218

#print axioms KWCoreSymHC3Lean218.cross_eq_pairing_integral
#print axioms KWCoreSymHC3Lean218.hSYM_actual
#print axioms KWCoreSymHC3Lean218.minimum_kw_target_of_deep_noSYM
