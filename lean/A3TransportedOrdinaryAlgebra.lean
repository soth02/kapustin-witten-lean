import A3StandardOrdinaryEquation
import A3OrdinaryIteration

noncomputable section
set_option maxHeartbeats 0
namespace KWA3TransportedOrdinaryAlgebra
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWOperatorConjugation KWAlignedAugmentedSource KWQuadraticEnergy
open KWA1Operator KWA1BackgroundInteraction KWA2QuadraticAlgebra
open KWA3GaugeJet KWA3GaugeRotation KWA3GaugeActualFirstJets KWA3RotationPhysical
open KWA4NahmPhysicalConnection KWA3StandardOrdinaryEquation

def mappedState (L : Vec →ₗ[ℝ] Vec) (v : Fields × Fields) : Fields × Fields :=
  (mappedFields L v.1,mappedFields L v.2)

theorem quadratic_map (L : Vec →ₗ[ℝ] Vec)
    (hL : ∀x y,bracket (L x) (L y)=L (bracket x y)) (v : Fields × Fields) :
    quadratic (mappedState L v) = fun r => L (quadratic v r) := by
  ext r
  fin_cases r <;>
    simp [quadratic,mappedState,mappedFields,kwRow,curvature,KWStaticKWAlgebra.exterior,
      codivergence,cov,hodge,map_add,map_sub,map_neg,←hL]

theorem interaction_map (L : Vec →ₗ[ℝ] Vec)
    (hL : ∀x y,bracket (L x) (L y)=L (bracket x y)) (B v : Fields × Fields) :
    boundedInteraction (mappedState L B) (mappedState L v) =
      fun r => L (boundedInteraction B v r) := by
  rw [boundedInteraction_apply]
  ext r
  fin_cases r <;>
    simp [boundedInteraction_apply,interaction,mappedState,mappedFields,
      linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,map_add,map_sub,map_neg,←hL]

/-- The original residual is transported as rows. This is not a definition
of the nonlinear source of a transformed background. -/
def transportedResidual (d : Data) (s : Amplitude) (B : Correction) : Output :=
  fun p r => inverseLinear d s (chartPoint d s p) (augmentedSource B 0 p r)

def transportedDifference (d : Data) (s : Amplitude) (B : Correction) : Correction :=
  normalizeCorrection d s (ordinaryReference d s-B)

/-- Only the actual first-order equation and Lie-bracket covariance are used.
No second derivatives of the gauge or nonlinear source covariance are asserted. -/
theorem small_standard_transported_equation (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀B v : Correction,∀p : Point,p∈halfSpace →
      boundaryPoint p∈physicalOrdinary d s →
      DifferentiableAt ℝ (correctionValue B) p →
      DifferentiableAt ℝ (correctionValue v) p → augmentedSource B v p=0 →
      physicalLinear standardReference (normalizeCorrection d s v) p =
        -transportedResidual d s B p-quadraticOutput (normalizeCorrection d s v) p+
        boundedInteraction (correctionValue (transportedDifference d s B) p)
          (correctionValue (normalizeCorrection d s v) p) := by
  obtain ⟨re,hre,he⟩ := small_standard_ordinary_equation d hd
  obtain ⟨rl,hrl,hl⟩ := small_actual_lie_actions d hd
  refine ⟨min re rl,lt_min hre hrl,?_⟩
  intro s hs B v p hp ho hB hv hsolve
  have eqn := he s (hs.trans_le (min_le_left _ _)) B v p hp ho hB hv hsolve
  have hq : chartPoint d s p ∈ ordinaryBoundary d := ho
  have lie := (hl s (hs.trans_le (min_le_right _ _)) _ hq).2.1
  have hquad := quadratic_map (inverseLinear d s (chartPoint d s p)) lie (correctionValue v p)
  have hinter := interaction_map (inverseLinear d s (chartPoint d s p)) lie
    (correctionValue (ordinaryReference d s-B) p) (correctionValue v p)
  have hstate (w : Correction) : correctionValue (normalizeCorrection d s w) p =
      mappedState (inverseLinear d s (chartPoint d s p)) (correctionValue w p) := rfl
  rw [eqn]
  simp only [quadraticOutput,hstate,transportedDifference,hstate,hquad,hinter]
  ext r
  simp only [transportedResidual,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,map_add,map_sub,map_neg]

end KWA3TransportedOrdinaryAlgebra
