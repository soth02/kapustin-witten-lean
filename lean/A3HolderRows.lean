import A3HolderSpace
import A3CutoffPhysical
import A2AlignedQuadratic

noncomputable section
set_option maxHeartbeats 0
namespace KWA3HolderRows
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra KWOperatorConjugation
open KWAlignedAugmentedSource KWQuadraticEnergy KWA1Operator KWA1BackgroundInteraction
open KWA2QuadraticAlgebra KWA2AlignedQuadratic KWA3StaticCommutator KWA3HolderSpace Set
open KWPrincipalSymbol

abbrev RowState := Fields × Fields

open KWA3TransverseSymmetry

private theorem matrix_action_add (M : CoefficientMatrix) (u v : Value) :
    matrixAction M (u+v) = matrixAction M u+matrixAction M v := by
  ext r k
  simp [matrixAction,mul_add,Finset.sum_add_distrib]

private theorem matrix_action_smul (M : CoefficientMatrix) (c : ℝ) (u : Value) :
    matrixAction M (c • u) = c • matrixAction M u := by
  ext r k
  simp [matrixAction,Finset.mul_sum,mul_left_comm]

private theorem field_value_add (u v : RowState) :
    fieldValue (u+v).1 (u+v).2 = fieldValue u.1 u.2+fieldValue v.1 v.2 := by
  ext r k
  fin_cases r <;> rfl

private theorem field_value_smul (c : ℝ) (u : RowState) :
    fieldValue (c • u).1 (c • u).2 = c • fieldValue u.1 u.2 := by
  ext r k
  fin_cases r <;> rfl

private theorem comm_add_left (g h : Point) (u : RowState) :
    commutator (g+h) u.1 u.2 = commutator g u.1 u.2+commutator h u.1 u.2 := by
  simp only [commutator_symbol,Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem comm_smul_left (c : ℝ) (g : Point) (u : RowState) :
    commutator (c • g) u.1 u.2 = c • commutator g u.1 u.2 := by
  simp only [commutator_symbol,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

private theorem comm_add_right (g : Point) (u v : RowState) :
    commutator g (u+v).1 (u+v).2 = commutator g u.1 u.2+commutator g v.1 v.2 := by
  simp only [commutator_symbol,field_value_add,matrix_action_add,smul_add,Finset.sum_add_distrib]

private theorem comm_smul_right (c : ℝ) (g : Point) (u : RowState) :
    commutator g (c • u).1 (c • u).2 = c • commutator g u.1 u.2 := by
  simp only [commutator_symbol,field_value_smul,matrix_action_smul,smul_comm (g _) c,
    Finset.smul_sum]
private def commutatorLinear : Point →ₗ[ℝ] RowState →ₗ[ℝ] Value :=
  LinearMap.mk₂ ℝ (fun g u => commutator g u.1 u.2)
    comm_add_left comm_smul_left comm_add_right comm_smul_right

/-- Continuous bilinear packaging of the literal eight-row commutator,
including its positive gauge row. No independent coefficient array occurs. -/
def boundedCommutator : Point →L[ℝ] RowState →L[ℝ] Value :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (RowState →ₗ[ℝ] Value) ≃ₗ[ℝ] (RowState →L[ℝ] Value)).toLinearMap.comp
      commutatorLinear)

theorem boundedCommutator_apply (g : Point) (u : RowState) :
    boundedCommutator g u = commutator g u.1 u.2 := rfl

def localizedSource (chi : Point → ℝ) (B : Correction) (p : Point) : Value :=
  -(chi p • augmentedSource B 0 p)
def localizedQuadratic (chi : Point → ℝ) (v : Correction) (p : Point) : Value :=
  -(chi p • quadraticOutput v p)
def localizedBackground (chi : Point → ℝ) (R B v : Correction) (p : Point) : Value :=
  chi p • boundedInteraction (correctionValue (R-B) p) (correctionValue v p)
def localizedCommutator (chi : Point → ℝ) (v : Correction) (p : Point) : Value :=
  commutator (cutoffGradient chi p) (v.1 p) (v.2 p)

theorem weightedHolder_cutoff {Ω : Set Point} {a gamma : ℝ} {chi : Point → ℝ}
    {f : Point → Value} (hΩ : HeightPatch Ω) (hchi : WeightedHolderOn Ω 0 gamma chi)
    (hf : WeightedHolderOn Ω a gamma f) :
    WeightedHolderOn Ω a gamma (fun p => chi p • f p) := by
  have h := weightedHolder_bilinear hΩ (ContinuousLinearMap.lsmul ℝ ℝ) hchi hf
  simpa only [zero_add,ContinuousLinearMap.lsmul_apply] using h

theorem source_holder {Ω : Set Point} {beta gamma : ℝ} {chi : Point → ℝ} (B : Correction)
    (hΩ : HeightPatch Ω) (hchi : WeightedHolderOn Ω 0 gamma chi)
    (he : WeightedHolderOn Ω (beta-2) gamma (fun p => augmentedSource B 0 p)) :
    WeightedHolderOn Ω (beta-2) gamma (localizedSource chi B) :=
  weightedHolder_neg (weightedHolder_cutoff hΩ hchi he)

theorem quadratic_holder {Ω : Set Point} {a gamma : ℝ} {chi : Point → ℝ} (v : Correction)
    (hΩ : HeightPatch Ω) (hchi : WeightedHolderOn Ω 0 gamma chi)
    (hv : WeightedHolderOn Ω a gamma (correctionValue v)) :
    WeightedHolderOn Ω (2*a) gamma (localizedQuadratic chi v) := by
  have hq := weightedHolder_bilinear hΩ bilinear hv hv
  have hq' : WeightedHolderOn Ω (2*a) gamma (quadraticOutput v) := by
    convert hq using 1
    · ring
    · funext p
      exact quadratic_eq_bilinear (correctionValue v p)
  exact weightedHolder_neg (weightedHolder_cutoff hΩ hchi hq')

theorem background_holder {Ω : Set Point} {a beta gamma : ℝ} {chi : Point → ℝ}
    (R B v : Correction) (hΩ : HeightPatch Ω) (hchi : WeightedHolderOn Ω 0 gamma chi)
    (hR : WeightedHolderOn Ω (beta-1) gamma (correctionValue (R-B)))
    (hv : WeightedHolderOn Ω a gamma (correctionValue v)) :
    WeightedHolderOn Ω (a+beta-1) gamma (localizedBackground chi R B v) := by
  have h := weightedHolder_cutoff hΩ hchi (weightedHolder_bilinear hΩ boundedInteraction hR hv)
  convert h using 1
  ring

theorem commutator_holder {Ω : Set Point} {a gamma : ℝ} {chi : Point → ℝ} (v : Correction)
    (hΩ : HeightPatch Ω) (hdchi : WeightedHolderOn Ω 0 gamma (cutoffGradient chi))
    (hv : WeightedHolderOn Ω a gamma (correctionValue v)) :
    WeightedHolderOn Ω a gamma (localizedCommutator chi v) := by
  have h := weightedHolder_bilinear hΩ boundedCommutator hdchi hv
  simpa only [zero_add,boundedCommutator_apply,correctionValue] using h

/-- The actual solved localized equation is exactly the sum of the four
fields whose weighted Holder estimates are proved above. -/
theorem localized_equation_four_sources (B R v : Correction) (chi : Point → ℝ) (p : Point)
    (hchi : DifferentiableAt ℝ chi p)
    (hB : DifferentiableAt ℝ (correctionValue B) p)
    (hv : DifferentiableAt ℝ (correctionValue v) p)
    (hsolve : augmentedSource B v p = 0) :
    physicalLinear R (scalarMultiply chi v) p =
      localizedSource chi B p + localizedQuadratic chi v p +
        localizedBackground chi R B v p + localizedCommutator chi v p := by
  rw [KWA3CutoffPhysical.localized_solved_equation B R v chi p hchi hB hv hsolve]
  simp only [localizedSource,localizedQuadratic,localizedBackground,localizedCommutator,
    smul_add,smul_sub,smul_neg,sub_eq_add_neg]
end KWA3HolderRows


