import Input1HiggsTDeriv063
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1StepARelC7066

theorem partial_scalar (q : Space) (i : Fin 3) (f : Space → ℝ) (d : ℝ)
    (hf : DifferentiableAt ℝ f q)
    (hd : HasDerivAt (fun s : ℝ => f (q + s • sigma i)) d 0) :
    modelPartial (fun z => f z • sigma 2) q i = d • sigma 2 := by
  have hl : HasDerivAt (fun s : ℝ => q + s • sigma i) (sigma i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (sigma i)).const_add q
  have h := (hf.smul_const (sigma 2)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  exact h.unique (hd.smul_const (sigma 2))

theorem partials (q : Space) (hq : 0 < q 2) :
    modelPartial (fun z => modelHiggs z 2) q 2 =
      (((q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2) ^ 2 - 8 * q 2 ^ 2 * modelQ q) /
        (2 * q 2 ^ 2 * modelQ q ^ 2)) • sigma 2 ∧
    modelPartial (fun z => modelConnection z 1) q 0 =
      ((modelQ q - 2 * q 0 ^ 2) / modelQ q ^ 2) • sigma 2 ∧
    modelPartial (fun z => modelConnection z 0) q 1 =
      (-(modelQ q - 2 * q 1 ^ 2) / modelQ q ^ 2) • sigma 2 := by
  have hc : ∀ k : Fin 3, DifferentiableAt ℝ (fun x : Space => x k) q := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hQd : DifferentiableAt ℝ modelQ q :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hQ : 0 < modelQ q := by unfold modelQ; positivity
  have hqn : modelQ q ≠ 0 := ne_of_gt hQ
  have htn : q 2 ≠ 0 := ne_of_gt hq
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hl (i k : Fin 3) : HasDerivAt
      (fun s : ℝ => (q + s • sigma i) k) ((sigma i) k) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id' (0 : ℝ)).const_mul ((sigma i) k)).const_add (q k)
  have hLQ (i : Fin 3) := (((hl i 0).pow 2).add ((hl i 1).pow 2)).add
    (((hl i 2).pow 2).const_mul (4/3 : ℝ))
  have hN := (((hl 2 0).pow 2).add ((hl 2 1).pow 2)).add
    (((hl 2 2).pow 2).const_mul (4 : ℝ))
  have hD := ((hl 2 2).const_mul (2 : ℝ)).mul (hLQ 2)
  have hA := (hN.div hD (by simpa using hden)).neg
  have hX := (hl 0 0).div (hLQ 0) (by simpa using hqn)
  have hW := ((hl 1 1).div (hLQ 1) (by simpa using hqn)).neg
  have hAd : DifferentiableAt ℝ
      (fun z : Space => -((z 0 ^ 2 + z 1 ^ 2 + 4 * z 2 ^ 2) /
        (2 * z 2 * modelQ z))) q := by
    simpa only [div_eq_mul_inv] using (((((hc 0).pow 2).add ((hc 1).pow 2)).add
      (((hc 2).pow 2).const_mul (4 : ℝ))).mul
        ((((hc 2).const_mul (2 : ℝ)).mul hQd).inv hden)).neg
  refine ⟨?_, ?_, ?_⟩
  · change modelPartial (fun z => -((z 0 ^ 2 + z 1 ^ 2 + 4 * z 2 ^ 2) /
        (2 * z 2 * modelQ z)) • sigma 2) q 2 = _
    apply partial_scalar q 2 _ _ hAd
    convert hA using 1 <;> simp [sigma, EuclideanSpace.single_apply, modelQ] at *
    field_simp
    <;> ring
  · change modelPartial (fun z => (z 0 / modelQ z) • sigma 2) q 0 = _
    apply partial_scalar q 0 _ _ (by simpa only [div_eq_mul_inv] using (hc 0).mul (hQd.inv hqn))
    convert hX using 1 <;> simp [sigma, EuclideanSpace.single_apply, modelQ] at *
    <;> ring
  · change modelPartial (fun z => (-z 1 / modelQ z) • sigma 2) q 1 = _
    apply partial_scalar q 1 _ _ (by simpa only [div_eq_mul_inv] using (hc 1).neg.mul (hQd.inv hqn))
    simp only [neg_div]
    convert hW using 1 <;> simp [sigma, EuclideanSpace.single_apply, modelQ, neg_div] at *
    <;> ring

theorem relation_c7 (q : Space) (hq : 0 < q 2) :
    modelHiggsDeriv q 2 2 =
      taubesBracket (modelHiggs q 1) (modelHiggs q 0) + modelCurvature q 0 1 := by
  obtain ⟨ht, hx, hw⟩ := partials q hq
  have hQ : modelQ q ≠ 0 := by
    have : 0 < modelQ q := by unfold modelQ; positivity
    exact ne_of_gt this
  have htn : q 2 ≠ 0 := ne_of_gt hq
  unfold modelHiggsDeriv modelCurvature
  rw [ht, hx, hw]
  ext j
  fin_cases j <;> simp [modelConnection, modelHiggs, taubesBracket, sigma,
    EuclideanSpace.single_apply]
  field_simp
  unfold modelQ
  ring

end Input1StepARelC7066
