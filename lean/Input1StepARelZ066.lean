import Input1StepAPartialsAB066
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717
open Input1StepAPartialsAB066
namespace Input1StepARelZ066

theorem partial_rows (q : Space) (hq : 0 < q 2) (i : Fin 3) :
    modelPartial (fun z => modelHiggs z 0) q i =
      -(fderiv ℝ (fun z : Space => (z 0^2-z 1^2)/(2*z 2*modelQ z)) q (sigma i)) • sigma 0
      - (fderiv ℝ (fun z : Space => (2*z 0*z 1)/(2*z 2*modelQ z)) q (sigma i)) • sigma 1 ∧
    modelPartial (fun z => modelHiggs z 1) q i =
      (fderiv ℝ (fun z : Space => (2*z 0*z 1)/(2*z 2*modelQ z)) q (sigma i)) • sigma 0
      - (fderiv ℝ (fun z : Space => (z 0^2-z 1^2)/(2*z 2*modelQ z)) q (sigma i)) • sigma 1 := by
  have hA := quotA_differentiableAt q hq
  have hB := quotB_differentiableAt q hq
  simp only [modelPartial, modelHiggs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_sub (hA.neg.smul_const _) (hB.smul_const _),
    fderiv_smul_const hA.neg, fderiv_neg, fderiv_smul_const hB,
    fderiv_sub (hB.smul_const _) (hA.smul_const _),
    fderiv_smul_const hB, fderiv_smul_const hA]
  simp

theorem relation_z (q : Space) (hq : 0 < q 2) :
    modelHiggsDeriv q 0 1 = modelHiggsDeriv q 1 0 ∧
      modelHiggsDeriv q 1 1 = -modelHiggsDeriv q 0 0 := by
  have hQ : modelQ q ≠ 0 := ne_of_gt (by unfold modelQ; positivity)
  have ht : q 2 ≠ 0 := ne_of_gt hq
  have h0 := partial_rows q hq 0
  have h1 := partial_rows q hq 1
  unfold modelHiggsDeriv
  rw [h0.1, h0.2, h1.1, h1.2, quotA_x q hq, quotA_w q hq,
    quotB_x q hq, quotB_w q hq]
  constructor <;> ext j <;> fin_cases j <;>
    simp [taubesBracket, modelConnection, modelHiggs, sigma, EuclideanSpace.single_apply] <;>
    field_simp <;> ring

end Input1StepARelZ066
