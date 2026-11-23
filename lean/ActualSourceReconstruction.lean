import LocalizedWeakSource

noncomputable section
set_option autoImplicit false
namespace KWActualSourceReconstruction
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3ConstantPrincipalRows KWWeakClifford KWWeakActualField
open KWLocalizedWeakSource KWWeakScalar KWWeakPrincipal KWDiracKernel
open MeasureTheory Filter

theorem actual_source_kernel_integrable (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi) (epsilon : ℝ) (heps : epsilon≠0)
    (x : Point) (r a : Fin 8) (k : Fin 3) :
    Integrable (fun y=>kernel epsilon (x-y) r a*
      localizedSource chi (approximation d s) (physicalField d s nu X) y (a,k)) := by
  apply (actual_weak_source_integrable d s nu hnu X he chi hchi epsilon heps x r a k).congr
  filter_upwards [actual_localized_source_eq_ae d s nu hnu X he chi hchi] with y hy
  have hc := congrArg (fun z : EuclideanRows=>z (a,k)) hy
  exact congrArg (fun z : ℝ=>kernel epsilon (x-y) r a*z) hc

/-- Exact regularized potential equation for the constructed source.
The positive cutoff commutator is retained in every one of the 24 entries. -/
theorem actual_source_regularized_identity (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi) (epsilon : ℝ) (heps : epsilon≠0)
    (x : Point) (r : Fin 8) (k : Fin 3) :
    (∑a : Fin 8,∫y,kernel epsilon (x-y) r a*
      localizedSource chi (approximation d s) (physicalField d s nu X) y (a,k))=
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*
        cutoffValue chi (physicalField d s nu X) (fieldSlot r k) y := by
  calc
    _ = ∑a : Fin 8,∫y,kernel epsilon (x-y) r a*
        constantPrincipal (localizedWeakDerivative chi (physicalField d s nu X)
          (physicalWeakDerivative d s nu hnu X)) y a k := by
      apply Finset.sum_congr rfl
      intro a _
      apply integral_congr_ae
      filter_upwards [actual_localized_source_eq_ae d s nu hnu X he chi hchi] with y hy
      have hc := congrArg (fun z : EuclideanRows=>z (a,k)) hy
      exact congrArg (fun z : ℝ=>kernel epsilon (x-y) r a*z) hc.symm
    _ = _ := actual_weak_regularized_identity d s nu hnu X he chi hchi epsilon heps x r k

end KWActualSourceReconstruction
