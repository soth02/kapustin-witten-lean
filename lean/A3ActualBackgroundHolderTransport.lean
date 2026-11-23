import A3ActualBackgroundHolderInverse
import A3ActualSourceHolderPolynomial
import A3GaugeActualFirstJets
import A3RotationAction
import A1PullbackJets
noncomputable section
namespace KWA3ActualBackgroundHolderTransport
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWAlignedAugmentedSource KWA1PullbackJets
open KWA1BackgroundInteraction KWA3HolderSpace KWA3InitialHolderData
open KWA3ActualBackgroundHolderGeometry KWA3ActualBackgroundHolderInverse
open KWA3RotationPhysical KWA3RotationAction KWA3RotationSmooth
open KWA3GaugeActualFirstJets KWA4FrameExtraction Set
open scoped ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

def covectorAction (K : Matrix (Fin 4) (Fin 4) ℝ) (z : State) : State :=
  (valuePull K z.1,valuePull K z.2)
private def covectorLinear : (Matrix (Fin 4) (Fin 4) ℝ) →ₗ[ℝ] State →ₗ[ℝ] State :=
  LinearMap.mk₂ ℝ covectorAction
    (by intro K L z; ext i k <;> simp [covectorAction,valuePull,add_mul,Finset.sum_add_distrib])
    (by intro c K z; ext i k <;> simp [covectorAction,valuePull,Finset.mul_sum,mul_assoc])
    (by intro K z w; ext i k <;> simp [covectorAction,valuePull,mul_add,Finset.sum_add_distrib])
    (by intro c K z; ext i k <;> simp [covectorAction,valuePull,Finset.mul_sum,mul_left_comm])
def boundedCovectorAction : (Matrix (Fin 4) (Fin 4) ℝ) →L[ℝ] State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (State →ₗ[ℝ] State) ≃ₗ[ℝ] (State →L[ℝ] State)).toLinearMap.comp
      covectorLinear)

theorem inverse_oneform_holder (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (K : Set BoundaryPoint) (hK : IsCompact K) (eta : ℝ) (he : eta≤1)
    (a gamma : ℝ) (hgamma : 0<gamma) (hg1 : gamma≤1) (v : Correction)
    (hf : WeightedHolderOn (heightWindow ((inverseBoundary d s) '' K) eta) a gamma
      (correctionValue v)) :
    WeightedHolderOn (heightWindow K eta) a gamma
      (correctionValue (correctionPullback (Function.invFun (collarMap d s)) v)) := by
  have hcomp := inverse_collar_holder d s hg K hK eta he a gamma hgamma (correctionValue v) hf
  have hcoef := compact_coefficient_holder univ (closedHeightWindow K) (heightWindow K eta)
    (jacobian (Function.invFun (collarMap d s))) isOpen_univ (closedHeightWindow_compact K hK)
    (subset_univ _) ((jacobian_smooth _ hg.2.2.2.1).of_le (by simp)).contDiffOn
    (heightWindow_subset_closed K eta he) (heightWindow_height K eta he) gamma hgamma hg1
  have hh := weightedHolder_bilinear (heightWindow_height K eta he) boundedCovectorAction hcoef hcomp
  simpa only [zero_add] using hh

/-- The actual inverse Nahm action preserves the supplied class on arbitrary
compact physical ordinary windows; convexity of the window is not assumed. -/
theorem normalize_holder (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K)
    (ho : K⊆physicalOrdinary d s) (eta : ℝ) (he : eta≤1)
    (a gamma : ℝ) (hgamma : 0<gamma) (hg1 : gamma≤1) (v : Correction)
    (hf : WeightedHolderOn (heightWindow K eta) a gamma (correctionValue v)) :
    WeightedHolderOn (heightWindow K eta) a gamma (correctionValue (normalizeCorrection d s v)) := by
  let U : Set Point := {p | boundaryPoint p∈physicalOrdinary d s}
  have hU : IsOpen U := (physicalOrdinary_open d s hg).preimage boundaryPoint_smooth.continuous
  have hQ := KWTargetFrameSmoothness.frame_smooth d hd s (fun q=>(hg.2.2.2.2.2.2 q).2)
  have hs := (transpose_contDiffOn _ _ ((physical_rotation_smooth d s hg hQ).of_le (by simp))).comp
    (boundaryPoint_smooth.of_le (by simp)).contDiffOn (fun _ hp=>hp)
  have hcoef := compact_coefficient_holder U (closedHeightWindow K) (heightWindow K eta)
    (fun p=>(physicalRotation d s (boundaryPoint p)).transpose) hU
    (closedHeightWindow_compact K hK) (fun _ hp=>ho hp.1)
    hs (heightWindow_subset_closed K eta he)
    (heightWindow_height K eta he) gamma hgamma hg1
  have hh := weightedHolder_bilinear (heightWindow_height K eta he) boundedStateAction hcoef hf
  simpa only [zero_add,boundedStateAction_apply] using hh

end KWA3ActualBackgroundHolderTransport
