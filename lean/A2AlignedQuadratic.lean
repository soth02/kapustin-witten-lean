import A2QuadraticAlgebra
import QuadraticEnergy
import A1BackgroundGlobal
import A1JetCoefficients

/-! The actual aligned quadratic KW output, with the inverse correction read
at the moved physical point. Its eight-row coefficient keeps both one-form
pullbacks, all two-form minors, and the unchanged scalar G/S output rows.
No scalar equation, source bound or measure-transport hypothesis is used. -/
noncomputable section
set_option maxHeartbeats 0
namespace KWA2AlignedQuadratic
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWStaticKWAlgebra KWOperatorConjugation KWAlignedAugmentedSource KWWeightedAugmentedSource
open KWA1Operator KWA1PullbackJets KWA1JetCoefficients KWA1BackgroundGlobal
open KWA2QuadraticAlgebra KWA2WeightedCore

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

private def stateLinear (K:Mat) : State→ₗ[ℝ]State where
  toFun:=statePull K
  map_add' u v:=by
    apply Prod.ext <;> ext i k <;>
      simp [statePull,valuePull,mul_add,Finset.sum_add_distrib]
  map_smul' c u:=by
    apply Prod.ext <;> ext i k <;>
      simp [statePull,valuePull,Finset.mul_sum,mul_left_comm]

def stateMap (K:Mat) : State→L[ℝ]State := (stateLinear K).toContinuousLinearMap

def finiteCoefficient (J K:Mat) : State→L[ℝ]State→L[ℝ]Value :=
  ((ContinuousLinearMap.compL ℝ State Value Value (outputMap J)).comp
    ((ContinuousLinearMap.compL ℝ State State Value).flip (stateMap K))).comp
      (bilinear.comp (stateMap K))

theorem finite_coefficient_apply (J K:Mat) (u v:State) :
    finiteCoefficient J K u v=outputMap J (bilinear (statePull K u) (statePull K v)) := rfl

def coefficient (d:Data) (s:Amplitude) (p:Point) : State→L[ℝ]State→L[ℝ]Value :=
  finiteCoefficient (jacobian (alignment d s) p)
    (jacobian (Function.invFun (alignment d s)) (alignment d s p))

def alignedQuadratic (d:Data) (s:Amplitude) (u:Correction) : Output :=
  coordinatePullback (alignment d s)
    (KWQuadraticEnergy.quadraticOutput (inverseCorrection d s u))

private theorem quadratic_zero : quadratic (0:State)=0 := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [quadratic,kwRow,curvature,KWStaticKWAlgebra.exterior,codivergence,cov,hodge,bracket]

theorem quadratic_eq_bilinear (u:State) : quadratic u=bilinear u u := by
  simpa [quadratic_zero] using quadratic_difference u 0

theorem bilinear_symmetric (u v:State) : bilinear u v=bilinear v u := by
  rw [bilinear_apply,bilinear_apply]
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [polarization,KWOperatorConjugation.linearQ,KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB,KWOperatorConjugation.linearG,cov,hodge,bracket] <;> ring

theorem coefficient_symmetric (d:Data) (s:Amplitude) (p:Point) (u v:State) :
    coefficient d s p u v=coefficient d s p v u := by
  unfold coefficient
  rw [finite_coefficient_apply,finite_coefficient_apply,bilinear_symmetric]

/-- Actual one-form inverse pullback; the evaluation point is F(p), while
both reconstructed correction values on the right are at p. -/
theorem aligned_quadratic_eq (d:Data) (s:Amplitude) (u:Correction)
    (hg:ValidGeometry d s) (p:Point) :
    alignedQuadratic d s u p=coefficient d s p (correctionValue u p) (correctionValue u p) := by
  have hinv : Function.invFun (alignment d s) (alignment d s p)=p :=
    Function.leftInverse_invFun hg.2.1.injective p
  change pullbackValue (jacobian (alignment d s) p)
    (quadratic (oneFormPullback (Function.invFun (alignment d s)) u.1 (alignment d s p),
      oneFormPullback (Function.invFun (alignment d s)) u.2 (alignment d s p))) = _
  rw [pullback_value,pullback_value,hinv]
  rw [quadratic_eq_bilinear]
  rfl

theorem aligned_quadratic_gauge_zero (d:Data) (s:Amplitude) (u:Correction) (p:Point) :
    alignedQuadratic d s u p 7=0 := rfl

/-- Exactly one height weight survives after bilinear evaluation of the
weighted correction. This identity holds for every real exponent. -/
theorem weighted_aligned_quadratic (d:Data) (s:Amplitude) (u:Correction)
    (hg:ValidGeometry d s) (nu:ℝ) (p:Point) (hp:p∈halfSpace) :
    weightedOutput nu (alignedQuadratic d s u) p=
      weight nu (p 3) • coefficient d s p
        (correctionValue (weightedCorrection nu u) p)
        (correctionValue (weightedCorrection nu u) p) := by
  have hy:0<p 3:=hp
  have hw:weight nu (p 3)≠0:=ne_of_gt (Real.rpow_pos_of_pos (div_pos hy (by linarith)) nu)
  rw [weightedOutput,aligned_quadratic_eq d s u hg p]
  simp only [value_weighted,map_smul,ContinuousLinearMap.smul_apply,smul_smul]
  congr 1
  field_simp

/-- The remaining multiplier is harmless only for nonnegative weights. -/
theorem weight_bounds (nu:ℝ) (hnu:0≤nu) (p:Point) (hp:p∈halfSpace) :
    0<weight nu (p 3) ∧ weight nu (p 3)≤1 := by
  have hy:0<p 3:=hp
  have hq:0<p 3/(1+p 3):=div_pos hy (by linarith)
  refine ⟨Real.rpow_pos_of_pos hq nu,?_⟩
  exact Real.rpow_le_one hq.le ((div_le_one (by linarith)).mpr (by linarith)) hnu

end KWA2AlignedQuadratic
