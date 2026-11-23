import StaticKWReconstruction
import OperatorConjugation
import ScalarCoordinateBridge
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Staged target vocabulary only. Total ambient fields are compared only on
the physical open half-space. Pullbacks include the actual Jacobian. -/
noncomputable section
open scoped ContDiff
namespace KWTargetPerturbation

abbrev Point := KWStaticKWDerivatives.Point
abbrev Field := KWStaticKWReconstruction.Field
abbrev Correction := Field × Field

def halfSpace : Set Point := {p | 0 < p 3}

def correctionValue (v : Correction) (p : Point) := (v.1 p, v.2 p)

def addCorrection (background v : Correction) : Correction := background + v

def subtractCorrection (v w : Correction) : Correction := v - w

def AgreeOnHalfSpace (v w : Correction) : Prop :=
  Set.EqOn (correctionValue v) (correctionValue w) halfSpace

def SmoothCorrection (v : Correction) : Prop :=
  ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue v) halfSpace

def gaugeRow (background v : Correction) (p : Point) : KWSU2Coordinates.Vec :=
  KWOperatorConjugation.gaugeS (background.1 p) (background.2 p)
    (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p)

theorem gauge_zero (background : Correction) (p : Point) :
    gaugeRow background 0 p = 0 := by
  have hz : KWStaticKWReconstruction.derivatives (0 : Field) p = 0 := by
    funext axis i k
    change deriv (fun _ : ℝ => (0 : ℝ)) (p axis) = 0
    exact deriv_const _ _
  simp [gaugeRow, KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
    hz, KWStaticKWAlgebra.bracket]

def coordinateVector (i : Fin 4) : Point := Pi.single i 1

def oneFormPullback (F : Point → Point) (A : Field) : Field :=
  fun p i k => ∑ j : Fin 4, (fderiv ℝ F p (coordinateVector i)) j * A (F p) j k

def correctionPullback (F : Point → Point) (v : Correction) : Correction :=
  (oneFormPullback F v.1, oneFormPullback F v.2)

theorem oneFormPullback_zero (F : Point → Point) : oneFormPullback F 0 = 0 := by
  funext p i k
  simp [oneFormPullback]

theorem oneFormPullback_id (A : Field) : oneFormPullback id A = A := by
  funext p i k
  simp [oneFormPullback, coordinateVector, Pi.single_apply]

theorem correctionPullback_zero (F : Point → Point) : correctionPullback F 0 = 0 := by
  simp [correctionPullback, oneFormPullback_zero]

theorem correctionPullback_id (v : Correction) : correctionPullback id v = v := by
  simp [correctionPullback, oneFormPullback_id]

theorem scalar_spatial_indices (p : Point) :
    KWScalarCoordinateBridge.spatialPoint p = (p 1, p 2, p 3) := rfl

/-- A nonidentity map must transform covectors, not merely their arguments. -/
theorem affine_dilation_pullback (A : Field) (p : Point) (i : Fin 4) (k : Fin 3) :
    oneFormPullback (fun q : Point => (2 : ℝ) • q) A p i k =
      2 * A ((2 : ℝ) • p) i k := by
  have hd : fderiv ℝ (fun q : Point => (2 : ℝ) • q) p =
      (2 : ℝ) • ContinuousLinearMap.id ℝ Point := by
    exact ((hasFDerivAt_id p).const_smul (2 : ℝ)).fderiv
  simp [oneFormPullback, hd, coordinateVector, Pi.single_apply]

end KWTargetPerturbation
