import A1PullbackJets
import A1BackgroundInteraction
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Concrete finite coefficient maps for the actual aligned eight-row
operator. No smallness or operator-norm estimate is assumed or proved. -/
noncomputable section
set_option maxHeartbeats 0
namespace KWA1LocalRows
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWOperatorConjugation KWAlignedAugmentedSource KWA1Operator
open KWRegularityImports KWA1PullbackJets KWA1IntegralBound
open KWStaticKWReconstruction (derivatives)
open scoped ContDiff

abbrev LocalData := (Fields×Fields)×(Jets×Jets)

def rows (B:Fields×Fields) (z:LocalData) : Value :=
  ![linearQ B.1 B.2 z.1.1 z.1.2 z.2.1 z.2.2 0 1,
    linearQ B.1 B.2 z.1.1 z.1.2 z.2.1 z.2.2 0 2,
    linearQ B.1 B.2 z.1.1 z.1.2 z.2.1 z.2.2 0 3,
    linearQ B.1 B.2 z.1.1 z.1.2 z.2.1 z.2.2 1 2,
    linearQ B.1 B.2 z.1.1 z.1.2 z.2.1 z.2.2 1 3,
    linearQ B.1 B.2 z.1.1 z.1.2 z.2.1 z.2.2 2 3,
    linearG B.1 B.2 z.1.1 z.1.2 z.2.2,
    gaugeS B.1 B.2 z.1.1 z.1.2 z.2.1]

def principal (z:Jets×Jets) : Value :=
  ![z.1 0 1-z.1 1 0+z.2 2 3-z.2 3 2,
    z.1 0 2-z.1 2 0-z.2 1 3+z.2 3 1,
    z.1 0 3-z.1 3 0+z.2 1 2-z.2 2 1,
    z.1 1 2-z.1 2 1+z.2 0 3-z.2 3 0,
    z.1 1 3-z.1 3 1-z.2 0 2+z.2 2 0,
    z.1 2 3-z.1 3 2+z.2 0 1-z.2 1 0,
    -(z.2 0 0+z.2 1 1+z.2 2 2+z.2 3 3),
    z.1 0 0+z.1 1 1+z.1 2 2+z.1 3 3]

private def principalLinear : (Jets×Jets)→ₗ[ℝ]Value where
  toFun:=principal
  map_add' u v:=by
    ext r k; fin_cases r <;> simp [principal] <;> ring
  map_smul' c u:=by
    ext r k; fin_cases r <;> simp [principal] <;> ring

private theorem rows_decomposition (B:Fields×Fields) (z:LocalData) :
    rows B z=KWA1BackgroundInteraction.boundedInteraction B z.1+principal z.2 := by
  rw [KWA1BackgroundInteraction.boundedInteraction_apply]
  ext r k; fin_cases r <;>
    simp [rows,principal,KWA1BackgroundInteraction.interaction,linearQ,linearC,
      linearB,linearG,gaugeS,cov,hodge] <;> abel

private def rowsLinear (B:Fields×Fields) : LocalData→ₗ[ℝ]Value where
  toFun:=rows B
  map_add' u v:=by
    simp only [rows_decomposition,Prod.fst_add,Prod.snd_add,map_add]
    rw [show principal (u.2+v.2)=principal u.2+principal v.2 from principalLinear.map_add _ _]
    abel
  map_smul' c u:=by
    simp only [rows_decomposition,Prod.smul_fst,Prod.smul_snd,map_smul]
    rw [show principal (c • u.2)=c • principal u.2 from principalLinear.map_smul _ _]
    simp [smul_add]

def rowsMap (B:Fields×Fields) : LocalData→L[ℝ]Value :=
  (rowsLinear B).toContinuousLinearMap


end KWA1LocalRows
