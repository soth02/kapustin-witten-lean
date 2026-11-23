import A1ActualCoefficients

/-! Exact height normalization of the actual coefficient map. The factor
y in each value slot moves to the inverse-Jacobian derivative and the
background; no unscaled singular coefficient norm is estimated. -/
noncomputable section
namespace KWA1ScaledAlgebra
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWAlignedAugmentedSource KWRegularityImports KWA1PullbackJets
open KWA1LocalRows KWA1JetCoefficients KWA1BackgroundInteraction

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace
abbrev Background := Fields×Fields
abbrev Input := Mat×Mat×(Fin 4→Mat)×Background

def scaledMap (J K:Mat) (D:Fin 4→Mat) (Z:Background) : JetValue→L[ℝ]Value :=
  (outputMap J).comp ((rowsMap Z).comp ((pulledMap K D).comp (referenceMap 1)))

def evaluate (q:Input) : JetValue→L[ℝ]Value :=
  scaledMap q.1 q.2.1 q.2.2.1 q.2.2.2

set_option maxHeartbeats 0 in
theorem rows_split (B:Background) (z:LocalData) :
    rows B z=boundedInteraction B z.1+principal z.2 := by
  rw [boundedInteraction_apply]
  ext r k; fin_cases r <;>
    simp [rows,principal,interaction,KWOperatorConjugation.linearQ,
      KWOperatorConjugation.linearC,KWOperatorConjugation.linearB,
      KWOperatorConjugation.linearG,KWOperatorConjugation.gaugeS,
      KWOperatorConjugation.cov,hodge] <;> abel

theorem rows_scale_values (y:ℝ) (B:Background) (z:LocalData) :
    rows B (y • z.1,z.2)=rows (y • B) z := by
  simp only [rows_split,map_smul,ContinuousLinearMap.smul_apply]

theorem pulled_reference_scaling (K:Mat) (dK:Fin 4→Mat) (y:ℝ) (x:JetValue) :
    pulledData K dK (referenceData y x)=
      (y • (pulledData K (y • dK) (referenceData 1 x)).1,
        (pulledData K (y • dK) (referenceData 1 x)).2) := by
  apply Prod.ext <;> apply Prod.ext <;> ext i k
  all_goals simp [pulledData,referenceData,slotValue,slotDerivative,valuePull,jetPull,
    Finset.mul_sum,Finset.sum_mul,mul_add,mul_assoc,mul_left_comm,mul_comm]

/-- Exact normalization, valid for every height scalar. The inverse
Jacobian and its derivative are not replaced by assigned arrays in the
actual consumers below. -/
theorem coefficient_scaling (J K:Mat) (dK:Fin 4→Mat) (B:Background) (y:ℝ) :
    (outputMap J).comp ((rowsMap B).comp ((pulledMap K dK).comp (referenceMap y)))=
      scaledMap J K (y • dK) (y • B) := by
  apply ContinuousLinearMap.ext
  intro x
  change pullbackValue J (rows B (pulledData K dK (referenceData y x)))=
    pullbackValue J (rows (y • B) (pulledData K (y • dK) (referenceData 1 x)))
  rw [pulled_reference_scaling,rows_scale_values]

theorem pulled_identity (z:LocalData) : pulledData (1:Mat) 0 z=z := by
  apply Prod.ext <;> apply Prod.ext <;> ext i k
  all_goals simp [pulledData,valuePull,jetPull,Matrix.one_apply]

theorem scaled_identity (B:Background) (x:JetValue) :
    scaledMap 1 1 0 B x=rows B (referenceData 1 x) := by
  change pullbackValue 1 (rows B (pulledData 1 0 (referenceData 1 x)))=_
  rw [pulled_identity,pullback_identity]

def actualInput (d:Data) (s:Amplitude) (p:Point) : Input :=
  let F:=alignment d s
  let H:=Function.invFun F
  (jacobian F p,jacobian H (F p),p 3 • jacobianJet H (F p),
    p 3 • correctionValue (approximation d s) (F p))

def referenceInput (d:Data) (p:Point) : Input :=
  (1,1,0,p 3 • correctionValue (staticBackground d) p)

theorem actual_scaled_map (d:Data) (s:Amplitude) (p:Point) :
    alignedCoefficients d s p=evaluate (actualInput d s p) :=
  coefficient_scaling _ _ _ _ _

theorem static_scaled_map (d:Data) (p:Point) :
    staticCoefficients d p=evaluate (referenceInput d p) := by
  have h:=coefficient_scaling (1:Mat) (1:Mat) 0
    (correctionValue (staticBackground d) p) (p 3)
  simp only [smul_zero] at h
  change staticCoefficients d p=
    scaledMap 1 1 0 (p 3 • correctionValue (staticBackground d) p)
  rw [←h]
  apply ContinuousLinearMap.ext
  intro x
  change rows (correctionValue (staticBackground d) p) (referenceData (p 3) x)=
    pullbackValue 1 (rows (correctionValue (staticBackground d) p)
      (pulledData 1 0 (referenceData (p 3) x)))
  rw [pulled_identity,pullback_identity]

theorem actual_scaled_difference (d:Data) (s:Amplitude) (p:Point) :
    differenceCoefficients d s p=
      evaluate (actualInput d s p)-evaluate (referenceInput d p) := by
  rw [differenceCoefficients,actual_scaled_map,static_scaled_map]

end KWA1ScaledAlgebra
