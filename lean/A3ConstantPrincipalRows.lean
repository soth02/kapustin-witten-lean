import A3PhysicalInteriorEntry
import KWPrincipalSymbol

noncomputable section
set_option maxHeartbeats 0
namespace KWA3ConstantPrincipalRows
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports KWMinimumTarget
open KWStaticKWAlgebra KWStaticKWReconstruction KWOperatorConjugation KWAlignedAugmentedSource
open KWA1LocalRows KWA1BackgroundInteraction KWA2QuadraticAlgebra
open KWA3PhysicalWeakRows KWA3PhysicalWeakField KWA3PhysicalInteriorEntry KWA3EnergyCarrier
open MeasureTheory

/-- The actual derivative part is independent of the background and of position.
All position dependence is confined to the zeroth-order interaction. -/
theorem rows_constant_principal (B : Fields × Fields) (z : LocalData) :
    rowsMap B z = principal z.2 + boundedInteraction B z.1 := by
  rw [boundedInteraction_apply]
  change rows B z = _
  ext r k
  fin_cases r <;>
    simp [rows,principal,interaction,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge] <;> abel

/-- Each constant coordinate symbol is precisely the existing Clifford-certified
matrix in the original q01,q02,q03,q12,q13,q23,G,S convention. -/
theorem principal_symbol_matches (axis : Fin 4) (v : Fin 8 → Vec)
    (r : Fin 8) (k : Fin 3) :
    principal (KWPrincipalSymbol.connectionJets axis v,
      KWPrincipalSymbol.higgsJets axis v) r k =
      ∑ c : Fin 8, KWPrincipalSymbol.symbol axis r c * v c k := by
  have h := KWPrincipalSymbol.symbol_matches_rows axis v r k
  change (∑ c : Fin 8, KWPrincipalSymbol.symbol axis r c * v c k) =
    rowsMap (0,0) ((0,0),(KWPrincipalSymbol.connectionJets axis v,
      KWPrincipalSymbol.higgsJets axis v)) r k at h
  rw [rows_constant_principal] at h
  simpa using h.symm

/-- Constant Euclidean first-order part, acting on the certified weak slots,
never on a totalized classical derivative of a rough field. -/
def constantPrincipal (dv : Point → Fin 4 → Slot → ℝ) (p : Point) : Value :=
  principal (fun axis i k => dv p axis (0,i,k),fun axis i k => dv p axis (1,i,k))

/-- The actual smooth background's zeroth-order coefficient, with all24 rows. -/
def physicalCoefficient (B : Correction) (p : Point) :
    (Fields × Fields) →L[ℝ] Value := boundedInteraction (correctionValue B p)

/-- Actual approximation source: seven KW rows with a zero affine-gauge forcing. -/
def physicalForcing (B : Correction) (p : Point) : Value := augmentedSource B 0 p

def constantPrincipalExpression (B v : Correction)
    (dv : Point → Fin 4 → Slot → ℝ) (p : Point) : Value :=
  constantPrincipal dv p + physicalCoefficient B p (correctionValue v p) +
    bilinear (correctionValue v p) (correctionValue v p) + physicalForcing B p

/-- Exact constant-principal decomposition of the literal nonlinear equation.
This finite identity assumes no equation, inverse, or regularity of the correction. -/
theorem constantPrincipalExpression_components (B v : Correction)
    (dv : Point → Fin 4 → Slot → ℝ) (p : Point) :
    constantPrincipalExpression B v dv p = componentRows B v dv p := by
  rw [← physicalWeakRows_components]
  unfold physicalWeakRows
  rw [rows_constant_principal]
  rfl

/-- Existing physical interior entry yields test equations in exactly the
constant-principal form used by the written local elliptic bootstrap. -/
theorem interior_entry_constant_principal_tests (d : Data) (s : Amplitude)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (hX : InteriorEntry d s nu hnu X)
    (f : Point → ℝ) (hf : scalarTest f) (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => f p * constantPrincipalExpression (approximation d s)
      (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p r k) halfSpaceMeasure ∧
    (∫ p, f p * constantPrincipalExpression (approximation d s)
      (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p r k
      ∂halfSpaceMeasure) = 0 := by
  simpa only [constantPrincipalExpression_components] using hX.2.2.2.2.2 f hf r k

end KWA3ConstantPrincipalRows
