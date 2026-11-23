import A1LocalRows
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Concrete finite coefficient maps for the actual aligned eight-row
operator. No smallness or operator-norm estimate is assumed or proved. -/
noncomputable section
set_option maxHeartbeats 0
namespace KWA1JetCoefficients
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWOperatorConjugation KWAlignedAugmentedSource KWA1Operator
open KWRegularityImports KWA1PullbackJets KWA1IntegralBound
open KWStaticKWReconstruction (derivatives)
open scoped ContDiff

open KWA1LocalRows

def slotValue (y:ℝ) (x:JetValue) (h:Fin 2) : Fields :=
  fun i k=>y*x (0,h,i,k)
def slotDerivative (x:JetValue) (h:Fin 2) : Jets :=
  fun axis i k=>x (axis.succ,h,i,k)

def referenceData (y:ℝ) (x:JetValue) : LocalData :=
  ((slotValue y x 0,slotValue y x 1),(slotDerivative x 0,slotDerivative x 1))

private def referenceLinear (y:ℝ) : JetValue→ₗ[ℝ]LocalData where
  toFun:=referenceData y
  map_add' x z:=by
    apply Prod.ext <;> apply Prod.ext <;> ext i k <;>
      simp [referenceData,slotValue,slotDerivative,mul_add]
  map_smul' c x:=by
    apply Prod.ext <;> apply Prod.ext <;> ext i k <;>
      simp [referenceData,slotValue,slotDerivative,mul_left_comm]

def referenceMap (y:ℝ) : JetValue→L[ℝ]LocalData :=
  (referenceLinear y).toContinuousLinearMap

def pulledData (K:Matrix (Fin 4) (Fin 4) ℝ)
    (dK:Fin 4→Matrix (Fin 4) (Fin 4) ℝ) (z:LocalData) : LocalData :=
  ((valuePull K z.1.1,valuePull K z.1.2),
    (jetPull K dK z.1.1 z.2.1,jetPull K dK z.1.2 z.2.2))

private def pulledLinear (K:Matrix (Fin 4) (Fin 4) ℝ)
    (dK:Fin 4→Matrix (Fin 4) (Fin 4) ℝ) : LocalData→ₗ[ℝ]LocalData where
  toFun:=pulledData K dK
  map_add' x z:=by
    apply Prod.ext <;> apply Prod.ext <;> ext i k
    all_goals simp [pulledData,valuePull,jetPull,mul_add,Finset.sum_add_distrib]
    all_goals abel
  map_smul' c x:=by
    apply Prod.ext <;> apply Prod.ext <;> ext i k
    all_goals simp [pulledData,valuePull,jetPull,Finset.mul_sum,Finset.sum_mul,
      mul_add,mul_assoc,mul_left_comm,mul_comm]

def pulledMap (K:Matrix (Fin 4) (Fin 4) ℝ)
    (dK:Fin 4→Matrix (Fin 4) (Fin 4) ℝ) : LocalData→L[ℝ]LocalData :=
  (pulledLinear K dK).toContinuousLinearMap

private def outputLinear (J:Matrix (Fin 4) (Fin 4) ℝ) : Value→ₗ[ℝ]Value where
  toFun:=pullbackValue J
  map_add' x z:=by
    ext r k; fin_cases r <;>
      simp [pullbackValue,smul_add,Finset.sum_add_distrib]
  map_smul' c x:=by
    ext r k; fin_cases r <;>
      simp [pullbackValue,smul_smul,mul_left_comm,mul_assoc,Finset.mul_sum]

def outputMap (J:Matrix (Fin 4) (Fin 4) ℝ) : Value→L[ℝ]Value :=
  (outputLinear J).toContinuousLinearMap

/-- The actual correction values and all96 actual derivatives are read
from the unweighted120 energy slots; positive height restores the Hardy slot. -/
theorem actual_referenceData (u:Correction) (p:Point) (hp:p∈halfSpace) :
    referenceData (p 3) (energyJet 0 u p)=
      ((u.1 p,u.2 p),(derivatives u.1 p,derivatives u.2 p)) := by
  have hy:p 3≠0:=ne_of_gt hp
  have hw:KWTargetEnergy.weightedCorrection 0 u=u:=by
    ext p i k <;> simp [KWTargetEnergy.weightedCorrection,KWTargetEnergy.weight]
  apply Prod.ext <;> apply Prod.ext
  · ext i k
    simp [referenceData,slotValue,energyJet_hardy,hw,coefficient,hy]
    field_simp
  · ext i k
    simp [referenceData,slotValue,energyJet_hardy,hw,coefficient,hy]
    field_simp
  · ext axis i k
    simp [referenceData,slotDerivative,energyJet_derivative,hw,coefficient,
      derivatives]
  · ext axis i k
    simp [referenceData,slotDerivative,energyJet_derivative,hw,coefficient,
      derivatives]

def alignedCoefficients (d:Data) (s:Amplitude) (p:Point) : JetValue→L[ℝ]Value :=
  let F:=alignment d s
  let H:=Function.invFun F
  (outputMap (jacobian F p)).comp
    ((rowsMap (correctionValue (approximation d s) (F p))).comp
      ((pulledMap (jacobian H (F p)) (jacobianJet H (F p))).comp (referenceMap (p 3))))

def staticCoefficients (d:Data) (p:Point) : JetValue→L[ℝ]Value :=
  (rowsMap (correctionValue (staticBackground d) p)).comp (referenceMap (p 3))

def differenceCoefficients (d:Data) (s:Amplitude) (p:Point) : JetValue→L[ℝ]Value :=
  alignedCoefficients d s p-staticCoefficients d p

end KWA1JetCoefficients
