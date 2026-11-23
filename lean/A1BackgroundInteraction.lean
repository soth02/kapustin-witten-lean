import A1Operator
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual lower-order dependence of all eight physical linearized rows.
Background derivatives never enter this identity. This is not the geometric
coefficient comparison for the aligned operator. -/
noncomputable section
set_option maxHeartbeats 0
namespace KWA1BackgroundInteraction
open KWStaticKWAlgebra KWOperatorConjugation KWTargetPerturbation
open KWAlignedAugmentedSource KWA1Operator

abbrev State := Fields × Fields

def interaction (X u:State) : Value :=
  ![linearQ X.1 X.2 u.1 u.2 0 0 0 1,
    linearQ X.1 X.2 u.1 u.2 0 0 0 2,
    linearQ X.1 X.2 u.1 u.2 0 0 0 3,
    linearQ X.1 X.2 u.1 u.2 0 0 1 2,
    linearQ X.1 X.2 u.1 u.2 0 0 1 3,
    linearQ X.1 X.2 u.1 u.2 0 0 2 3,
    linearG X.1 X.2 u.1 u.2 0,gaugeS X.1 X.2 u.1 u.2 0]

private theorem interaction_add_left (X Y u:State) :
    interaction (X+Y) u=interaction X u+interaction Y u := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [interaction,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,bracket] <;> ring
private theorem interaction_smul_left (c:ℝ) (X u:State) :
    interaction (c • X) u=c • interaction X u := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [interaction,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,bracket] <;> ring
private theorem interaction_add_right (X u v:State) :
    interaction X (u+v)=interaction X u+interaction X v := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [interaction,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,bracket] <;> ring
private theorem interaction_smul_right (c:ℝ) (X u:State) :
    interaction X (c • u)=c • interaction X u := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [interaction,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,bracket] <;> ring

private def interactionLinear : State →ₗ[ℝ] State →ₗ[ℝ] Value :=
  LinearMap.mk₂ ℝ interaction interaction_add_left interaction_smul_left
    interaction_add_right interaction_smul_right

def boundedInteraction : State →L[ℝ] State →L[ℝ] Value :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (State →ₗ[ℝ] Value) ≃ₗ[ℝ] (State →L[ℝ] Value)).toLinearMap.comp
      interactionLinear)

theorem boundedInteraction_apply (X u:State) : boundedInteraction X u=interaction X u := rfl

/-- The correction's actual coordinate derivatives cancel. No regularity
hypothesis and no supplied estimate for a derivative of the background occur. -/
theorem actual_background_difference (X Y u:Correction) (p:Point) :
    physicalLinear X u p-physicalLinear Y u p=
      boundedInteraction (correctionValue (X-Y) p) (correctionValue u p) := by
  rw [boundedInteraction_apply]
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [physicalLinear,interaction,correctionValue,linearQ,linearC,linearB,
      linearG,gaugeS,cov,hodge,bracket] <;> ring

/-- Finite, actual zeroth-order bound; the geometric background difference
for the literal aligned approximation must still be established separately. -/
theorem actual_background_difference_bound (X Y u:Correction) (p:Point) :
    ‖physicalLinear X u p-physicalLinear Y u p‖ ≤
      ‖boundedInteraction‖*‖correctionValue (X-Y) p‖*‖correctionValue u p‖ := by
  rw [actual_background_difference]
  exact boundedInteraction.le_opNorm₂ _ _

end KWA1BackgroundInteraction
