import P8WeakCliffordActualCaccioppoli
import P8ActualSobolevSupport
import P8ForceAbsorption
import P8Absorption
import P8UniformIntegrability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWP8ActualGain
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWWeakClifford KWActualWeakForce
open KWP8Truncation KWP8UniformIntegrability KWP8ActualSobolev KWScalarWeakSobolev
open KWP4Absorption KWP8ForceAbsorption MeasureTheory Set Filter
open scoped ENNReal NNReal

def gainCoefficient : ℝ := 38400*sobolevEnergyC*quadraticC^2

theorem gainCoefficient_nonneg : 0≤gainCoefficient := by
  unfold gainCoefficient sobolevEnergyC
  positivity

/-- Actual nonlinear testing, integrability, Sobolev and same-field Hölder
produce a bound independent of the finite truncation. Local L8 on the support is
explicit here and supplied by the accepted098 theorem in the final consumer.
The smallness premise is the original field's L4 norm on the cutoff support. -/
theorem actual_uniform_p8_norm
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (η : Point→ℝ) (hη : scalarTest η)
    (hu8 : MemLp (fieldVector (physicalField d s nu X)) 8
      (halfSpaceMeasure.restrict (tsupport η)))
    (hsmall : (eLpNorm (fieldVector (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict (tsupport η))).toReal≤criticalThreshold gainCoefficient) :
    ∃C : ℝ≥0∞,C<⊤∧∀L : ℝ,0<L→
      eLpNorm (physicalP8Scalar d s nu X η L) 4 volume≤C := by
  let K := tsupport η
  let mu := halfSpaceMeasure.restrict K
  let U := fieldVector (physicalField d s nu X)
  let J := weakGradient (physicalWeakDerivative d s nu hnu X)
  let F := actualForce (approximation d s) (physicalField d s nu X)
  have hK : IsCompact K := hη.2.1
  have hu : MemLp U 4 mu := he.2.2.1 K hK
  have hui := physical_uniform_data d s nu X η hη hu8
  have hμle : mu≤volume := Measure.restrict_le_self.trans Measure.restrict_le_self
  obtain ⟨M,T,_,_,hb⟩ := compact_force_bound (approximation d s) K hK
    (he.2.2.2.2.1.continuousOn.mono hη.2.2)
    (he.2.2.2.2.2.1.continuousOn.mono hη.2.2)
  have hFb : ∀ᵐp ∂mu,‖F p‖≤quadraticC*‖U p‖^2+M*‖U p‖+T := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact hb (physicalField d s nu X) p hp
  let B0 := ∫p,‖U p‖^8*∑i : Fin 4,(D η i p)^2 ∂mu
  let V8 := ∫p,η p^2*‖U p‖^8 ∂mu
  let V6 := ∫p,η p^2*‖U p‖^6 ∂mu
  let budget := 12800*sobolevEnergyC*(B0+3*M^2*V8+3*T^2*V6)
  refine ⟨ENNReal.ofReal (1+2*budget),ENNReal.ofReal_lt_top,?_⟩
  intro L hL
  have hi := physical_p8_finite_data d s hg nu hnu X he η hη L hL
  have hSob := physical_p8_scalar_sobolev_local_energy d s hg nu hnu X η hη L hL
  have hCacc := actual_p8_caccioppoli d s hg nu hnu X he η hη L hL
  have hψ : MemLp (fun p=>η p*H L (U p)) 4 mu := hSob.1.mono_measure hμle
  have hForce := truncated_force_integral mu L hL quadraticC M T η U F hu hψ hFb
    hi.force_integrable hui.eight_integrable hui.six_integrable
  have hnorm : eLpNorm (fun p=>η p*H L (U p)) 4 mu=
      eLpNorm (physicalP8Scalar d s nu X η L) 4 volume :=
    physical_p8_scalar_norm_restrict d s nu X η hη L
  rw [hnorm] at hForce
  have hS : 0≤sobolevEnergyC := by unfold sobolevEnergyC;positivity
  have hbudget := KWP8Absorption.energy_budget sobolevEnergyC quadraticC M T (eLpNorm U 4 mu).toReal
    (eLpNorm (physicalP8Scalar d s nu X η L) 4 volume).toReal
    (∫p,∑i : Fin 4,p8Psi L η U J p i^2 ∂mu)
    (∫p,theta L (U p)*‖U p‖^2*∑i : Fin 4,(D η i p)^2 ∂mu)
    (∫p,η p^2*theta L (U p)*‖F p‖^2 ∂mu) B0 V8 V6
    hS hSob.2 hCacc (hui.boundary_le L hL) hForce
  exact absorbed_eLpNorm volume (physicalP8Scalar d s nu X η L) hSob.1
    gainCoefficient (eLpNorm U 4 mu).toReal budget gainCoefficient_nonneg
    ENNReal.toReal_nonneg hsmall hbudget

end KWP8ActualGain
