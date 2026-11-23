import RadialDefinitions718
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717
namespace Input1StepARelC45066

 theorem bracket_axis (a b : ℝ) : taubesBracket (a • sigma 2) (b • sigma 2) = 0 := by
  ext j
  fin_cases j <;> simp [taubesBracket, sigma, EuclideanSpace.single_apply]

set_option maxHeartbeats 800000 in
 theorem partial_higgs (q : Space) (hq : 0 < q 2) (i : Fin 3) (hi : i ≠ 2) :
    modelPartial (fun z => modelHiggs z 2) q i =
      ((8/3 : ℝ) * q 2 * q i / modelQ q ^ 2) • sigma 2 := by
  have hc := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := q)
  have hQ := ((hc 0).mul (hc 0) |>.add ((hc 1).mul (hc 1))).add
    (((hc 2).mul (hc 2)).const_mul (4/3 : ℝ))
  have hN := ((hc 0).mul (hc 0) |>.add ((hc 1).mul (hc 1))).add
    (((hc 2).mul (hc 2)).const_mul (4 : ℝ))
  have hD := ((hc 2).const_mul (2 : ℝ)).mul hQ
  have hQp : 0 < modelQ q := by unfold modelQ; positivity
  have hDn : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hInv := (hasDerivAt_inv hDn).comp_hasFDerivAt_of_eq q hD (by simp [modelQ, pow_two])
  have h := ((hN.mul hInv).neg.smul_const (sigma 2))
  have hfun : (fun z : Space => -( (z 0 * z 0 + z 1 * z 1 + 4 * (z 2 * z 2)) *
      (2 * z 2 * (z 0 * z 0 + z 1 * z 1 + 4/3 * (z 2 * z 2)))⁻¹) • sigma 2) =
      (fun z => modelHiggs z 2) := by
    funext z
    simp [modelHiggs, modelQ, pow_two, div_eq_mul_inv]
  have h := h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => (congrFun hfun z).symm))
  unfold modelPartial
  rw [h.fderiv]
  have hi01 : i = 0 ∨ i = 1 := by revert hi; fin_cases i <;> decide
  rcases hi01 with rfl | rfl <;>
    simp [ContinuousLinearMap.smulRight_apply, sigma, EuclideanSpace.single_apply, modelQ, pow_two] <;>
    (try simp only [← neg_smul]) <;> apply congrArg (fun r : ℝ => r • sigma 2) <;>
    dsimp [modelQ] at hQp hDn ⊢ <;> simp only [← pow_two] <;> field_simp [ne_of_gt hq, ne_of_gt hQp] <;> ring

set_option maxHeartbeats 800000 in
 theorem partial_ratio (q : Space) (hq : 0 < q 2) (k : Fin 3) (hk : k ≠ 2) :
    modelPartial (fun z => (z k / modelQ z) • sigma 2) q 2 =
      (-((8/3 : ℝ) * q 2 * q k / modelQ q ^ 2)) • sigma 2 := by
  have hc := fun j : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := q)
  have hQ := ((hc 0).mul (hc 0) |>.add ((hc 1).mul (hc 1))).add
    (((hc 2).mul (hc 2)).const_mul (4/3 : ℝ))
  have hQp : 0 < modelQ q := by unfold modelQ; positivity
  have hInv := (hasDerivAt_inv (ne_of_gt hQp)).comp_hasFDerivAt_of_eq q hQ
    (by simp [modelQ, pow_two])
  have h := ((hc k).mul hInv).smul_const (sigma 2)
  have hfun : (fun z : Space => (z k *
      (z 0 * z 0 + z 1 * z 1 + 4/3 * (z 2 * z 2))⁻¹) • sigma 2) =
      (fun z => (z k / modelQ z) • sigma 2) := by
    funext z; simp [modelQ, pow_two, div_eq_mul_inv]
  have h := h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => (congrFun hfun z).symm))
  unfold modelPartial
  rw [h.fderiv]
  have hk01 : k = 0 ∨ k = 1 := by revert hk; fin_cases k <;> decide
  rcases hk01 with rfl | rfl <;>
    simp [ContinuousLinearMap.smulRight_apply, sigma, EuclideanSpace.single_apply, modelQ, pow_two] <;>
    (try simp only [← neg_smul]) <;> apply congrArg (fun r : ℝ => r • sigma 2) <;>
    dsimp [modelQ] at hQp ⊢ <;> simp only [← pow_two] <;>
    field_simp [ne_of_gt hQp] <;> ring

 theorem curvature_wt (q : Space) (hq : 0 < q 2) :
    modelCurvature q 1 2 = ((8/3 : ℝ) * q 2 * q 0 / modelQ q ^ 2) • sigma 2 := by
  have hzero : (fun z : Space => modelConnection z 2) = fun _ => 0 := by
    funext z; exact modelConnection_y_zero z
  have hone : (fun z : Space => modelConnection z 1) =
      fun z => (z 0 / modelQ z) • sigma 2 := by funext z; simp [modelConnection]
  unfold modelCurvature
  rw [hzero, hone, modelConnection_y_zero]
  simp only [modelPartial, fderiv_const, ContinuousLinearMap.zero_apply, zero_sub]
  rw [← modelPartial, partial_ratio q hq 0 (by decide)]
  simp [neg_smul]; ext j; fin_cases j <;> simp [taubesBracket]

 theorem curvature_tx (q : Space) (hq : 0 < q 2) :
    modelCurvature q 2 0 = ((8/3 : ℝ) * q 2 * q 1 / modelQ q ^ 2) • sigma 2 := by
  have hzero : (fun z : Space => modelConnection z 2) = fun _ => 0 := by
    funext z; exact modelConnection_y_zero z
  have hneg : (fun z : Space => modelConnection z 0) =
      fun z => -((z 1 / modelQ z) • sigma 2) := by
    funext z; simp [modelConnection, neg_div, neg_smul]
  unfold modelCurvature
  rw [hzero, hneg, modelConnection_y_zero]
  simp only [modelPartial, fderiv_const, ContinuousLinearMap.zero_apply, sub_zero]
  rw [fderiv_neg]
  simp only [ContinuousLinearMap.neg_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero]
  change -modelPartial (fun z => (z 1 / modelQ z) • sigma 2) q 2 + _ = _
  rw [partial_ratio q hq 1 (by decide)]
  simp [neg_smul]; ext j; fin_cases j <;> simp [taubesBracket]

 theorem higgs_horizontal (q : Space) (hq : 0 < q 2) (i : Fin 3) (hi : i ≠ 2) :
    modelHiggsDeriv q i 2 = ((8/3 : ℝ) * q 2 * q i / modelQ q ^ 2) • sigma 2 := by
  unfold modelHiggsDeriv
  rw [partial_higgs q hq i hi]
  have hb : taubesBracket (modelConnection q i) (modelHiggs q 2) = 0 := by
    exact bracket_axis _ _
  rw [hb, add_zero]

 theorem relation_c45 (q : Space) (hq : 0 < q 2) :
    modelHiggsDeriv q 0 2 = modelCurvature q 1 2 ∧
      modelHiggsDeriv q 1 2 = modelCurvature q 2 0 := by
  constructor
  · rw [higgs_horizontal q hq 0 (by decide), curvature_wt q hq]
  · rw [higgs_horizontal q hq 1 (by decide), curvature_tx q hq]
end Input1StepARelC45066
