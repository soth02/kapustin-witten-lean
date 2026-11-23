import KerRealEvenSixRawRows1174
import KerRealEvenSixPolynomialAdapter1226
import KerRealOriginalPotentialSystem985
import MinimumTarget
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixConjugatedRows1233
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem line_field (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (k : ℕ) :
    DifferentiableAt ℝ (fun t => co 2 k f (Function.update z 2 t)) (z 2) := by
  have ho : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  have hfz := (hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hl : DifferentiableAt ℝ (Function.update z (2 : Fin 3)) (z 2) :=
    (contDiff_update (𝕜 := ℝ) (∞ : WithTop ℕ∞) z (2 : Fin 3)).contDiffAt.differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (co 2 k f) z := by
    exact hfz.inner ℝ (differentiableAt_const _)
  have hc' : DifferentiableAt ℝ (co 2 k f) (Function.update z 2 (z 2)) := by
    simpa only [Function.update_eq_self] using hc
  exact hc'.comp (z 2) hl

theorem line_potential (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    DifferentiableAt ℝ
      (fun t => U d (insertTime 0 (Function.update z 2 t))) (z 2) := by
  have ho : IsOpen KWMinimumTarget.scalarHalfSpace :=
    isOpen_lt continuous_const continuous_snd.snd
  have hsz : (z 0, z 1, z 2) ∈ KWMinimumTarget.scalarHalfSpace := hz
  have hu := (hs.1.contDiffAt (ho.mem_nhds hsz)).differentiableAt (by norm_num)
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : SpatialPoint => (q 0, q 1, q 2)) :=
    (contDiff_apply ℝ ℝ 0).prodMk ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))
  have hU : DifferentiableAt ℝ (fun q : SpatialPoint => U d (insertTime 0 q)) z := by
    change DifferentiableAt ℝ (fun q : SpatialPoint => d.scalar (q 0, q 1, q 2)) z
    exact hu.comp z (hc.contDiffAt.differentiableAt (by norm_num))
  have hl : DifferentiableAt ℝ (Function.update z (2 : Fin 3)) (z 2) :=
    (contDiff_update (𝕜 := ℝ) (∞ : WithTop ℕ∞) z (2 : Fin 3)).contDiffAt.differentiableAt (by norm_num)
  have hU' : DifferentiableAt ℝ (fun q : SpatialPoint => U d (insertTime 0 q))
      (Function.update z 2 (z 2)) := by
    simpa only [Function.update_eq_self] using hU
  exact hU'.comp (z 2) hl

theorem weighted_rule (u v : SpatialPoint → ℝ) (z : SpatialPoint) (s : ℝ)
    (hu : DifferentiableAt ℝ (fun t => u (Function.update z 2 t)) (z 2))
    (hv : DifferentiableAt ℝ (fun t => v (Function.update z 2 t)) (z 2)) :
    spatialCoordDeriv (fun q => Real.exp (u q) * (s * v q)) z 2 =
      Real.exp (u z) * (s * (spatialCoordDeriv v z 2 + spatialCoordDeriv u z 2 * v z)) := by
  have h := (hu.hasDerivAt.exp.mul (hv.hasDerivAt.const_mul s)).deriv
  simp only [Function.update_eq_self] at h
  change deriv (fun t => Real.exp (u (Function.update z 2 t)) *
    (s * v (Function.update z 2 t))) (z 2) = _
  rw [h]
  unfold spatialCoordDeriv
  ring

def ConjugatedRows1224 : Prop :=
∀ (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0),
    ∀ z ∈ spatialH,
      spatialCoordDeriv (co 2 0 f) z 2 - spatialCoordDeriv (co 2 2 f) z 0 -
        spatialCoordDeriv (co 2 3 f) z 1 = 0 ∧
      -spatialCoordDeriv (co 2 1 f) z 2 + spatialCoordDeriv (co 2 2 f) z 1 -
        spatialCoordDeriv (co 2 3 f) z 0 = 0 ∧
      spatialCoordDeriv (fun q => weight d q * ((Real.sqrt 2)⁻¹ * co 2 4 f q)) z 2 =
        -polyP d z * co 2 3 f z + polyQ z * co 2 2 f z ∧
      spatialCoordDeriv (fun q => weight d q * ((Real.sqrt 2)⁻¹ * co 2 5 f q)) z 2 =
        -polyP d z * co 2 2 f z - polyQ z * co 2 3 f z

theorem conjugated_rows1233 : ConjugatedRows1224 := by
  intro d hs f hf hker z hz
  have rows := (KerRealEvenSixRawRows1174.hpt_eq_zero_iff_residualsEven6 d f z).mp (hker z hz)
  have r18 := rows 10
  have r15 := rows 9
  have r5 := rows 2
  have r4 := rows 1
  change spatialCoordDeriv (co 2 0 f) z 2 - spatialCoordDeriv (co 2 2 f) z 0 -
    spatialCoordDeriv (co 2 3 f) z 1 = 0 at r18
  change -spatialCoordDeriv (co 2 1 f) z 2 + spatialCoordDeriv (co 2 2 f) z 1 -
    spatialCoordDeriv (co 2 3 f) z 0 = 0 at r15
  have hU := line_potential d hs z hz
  have hF := line_field f hf z hz 4
  have hK := line_field f hf z hz 5
  have ruleF := weighted_rule (fun q => U d (insertTime 0 q)) (co 2 4 f) z
    (Real.sqrt 2)⁻¹ hU hF
  have ruleK := weighted_rule (fun q => U d (insertTime 0 q)) (co 2 5 f) z
    (Real.sqrt 2)⁻¹ hU hK
  change Real.exp (-U d (insertTime 0 z)) *
    (-Pr d (insertTime 0 z) * co 2 3 f z + Pi d (insertTime 0 z) * co 2 2 f z) -
    (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 2 4 f) z 2 +
      KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z) * co 2 4 f z) = 0 at r5
  change Real.exp (-U d (insertTime 0 z)) *
    (Pr d (insertTime 0 z) * co 2 2 f z + Pi d (insertTime 0 z) * co 2 3 f z) +
    (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 2 5 f) z 2 +
      KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z) * co 2 5 f z) = 0 at r4
  obtain ⟨hp, hq⟩ := KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z
  rw [hp, hq, KerRealOriginalPotentialSystem985.gradient_insertTime985] at r5 r4
  have hw : 0 < weight d z := Real.exp_pos _
  have cancel : weight d z * Real.exp (-U d (insertTime 0 z)) = 1 := by
    unfold weight
    rw [← Real.exp_add]
    simp
  have e5 := congrArg (fun r : ℝ => weight d z * r) r5
  have e4 := congrArg (fun r : ℝ => weight d z * r) r4
  simp only [mul_sub, mul_add, ← mul_assoc, cancel, one_mul, mul_zero] at e5 e4
  refine ⟨r18, r15, ?_, ?_⟩
  · change spatialCoordDeriv (fun q => Real.exp (U d (insertTime 0 q)) *
      ((Real.sqrt 2)⁻¹ * co 2 4 f q)) z 2 = _
    rw [ruleF]
    change weight d z * ((Real.sqrt 2)⁻¹ *
      (spatialCoordDeriv (co 2 4 f) z 2 +
        spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) z 2 * co 2 4 f z)) = _
    linear_combination -e5
  · change spatialCoordDeriv (fun q => Real.exp (U d (insertTime 0 q)) *
      ((Real.sqrt 2)⁻¹ * co 2 5 f q)) z 2 = _
    rw [ruleK]
    change weight d z * ((Real.sqrt 2)⁻¹ *
      (spatialCoordDeriv (co 2 5 f) z 2 +
        spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) z 2 * co 2 5 f z)) = _
    linear_combination e4

end KerRealEvenSixConjugatedRows1233
