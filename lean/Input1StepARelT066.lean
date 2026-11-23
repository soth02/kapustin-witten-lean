import Input1HiggsTDeriv063
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717
namespace Input1StepARelT066

/-- Scalar projection of the literal vector covariant derivative. -/
theorem covariant_component (q : Space) (hq : 0 < q 2)
    (i j : Fin 3) (hi : i ≠ 2) :
    modelHiggsDeriv q 2 i j = 2 * modelHiggs q 2 2 * modelHiggs q i j := by
  have hd : DifferentiableAt ℝ (fun z : Space => modelHiggs z i) q :=
    (differentiableAt_piLp 2).mpr
      (fun k => Input1HiggsTDeriv063.higgs_differentiableAt q hq i k hi)
  have hp := fderiv_comp q (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt hd
  have he : fderiv ℝ (fun z : Space => modelHiggs z i j) q (sigma 2) =
      (fderiv ℝ (fun z : Space => modelHiggs z i) q (sigma 2)) j := by
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply] using congrArg (fun L => L (sigma 2)) hp
  unfold modelHiggsDeriv modelPartial
  rw [modelConnection_y_zero]
  have hz : taubesBracket 0 (modelHiggs q i) = 0 := by
    ext k; fin_cases k <;> simp [taubesBracket]
  rw [hz, add_zero, ← he]
  exact (Input1HiggsTDeriv063.higgs_tderiv q hq i j hi).2

/-- Algebra only: the two bracket rows with the literal minus-two-cross convention. -/
theorem bracket_rows (q : Space) :
    taubesBracket (modelHiggs q 0) (modelHiggs q 2) =
        (2 * modelHiggs q 2 2) • modelHiggs q 1 ∧
    -taubesBracket (modelHiggs q 1) (modelHiggs q 2) =
        (2 * modelHiggs q 2 2) • modelHiggs q 0 := by
  constructor <;> ext j <;> fin_cases j <;>
    simp [taubesBracket, modelHiggs, sigma, EuclideanSpace.single_apply] <;> ring

theorem relation_t (q : Space) (hq : 0 < q 2) :
    modelHiggsDeriv q 2 1 = taubesBracket (modelHiggs q 0) (modelHiggs q 2) ∧
      modelHiggsDeriv q 2 0 = -taubesBracket (modelHiggs q 1) (modelHiggs q 2) := by
  rw [(bracket_rows q).1, (bracket_rows q).2]
  constructor <;> ext j
  · exact covariant_component q hq 1 j (by decide)
  · exact covariant_component q hq 0 j (by decide)

end Input1StepARelT066
