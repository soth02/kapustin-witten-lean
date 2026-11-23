import RadialDefinitions718
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1StepAPartialsAB066

theorem quotA_differentiableAt (q : Space) (hq : 0 < q 2) :
    DifferentiableAt ℝ (fun x : Space => (x 0 ^ 2 - x 1 ^ 2) / (2 * x 2 * modelQ x)) q := by

  have hc : ∀ k : Fin 3, DifferentiableAt ℝ (fun x : Space => x k) q := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hQd : DifferentiableAt ℝ (fun x : Space => modelQ x) q :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hDen : DifferentiableAt ℝ (fun x : Space => 2 * x 2 * modelQ x) q :=
    ((hc 2).const_mul (2 : ℝ)).mul hQd
  have hQpos : 0 < modelQ q := by unfold modelQ; positivity
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  simpa only [div_eq_mul_inv] using
    (((hc 0).pow 2).sub ((hc 1).pow 2)).mul (hDen.inv hden)


theorem quotB_differentiableAt (q : Space) (hq : 0 < q 2) :
    DifferentiableAt ℝ (fun x : Space => (2 * x 0 * x 1) / (2 * x 2 * modelQ x)) q := by

  have hc : ∀ k : Fin 3, DifferentiableAt ℝ (fun x : Space => x k) q := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hQd : DifferentiableAt ℝ (fun x : Space => modelQ x) q :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hDen : DifferentiableAt ℝ (fun x : Space => 2 * x 2 * modelQ x) q :=
    ((hc 2).const_mul (2 : ℝ)).mul hQd
  have hQpos : 0 < modelQ q := by unfold modelQ; positivity
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  simpa only [div_eq_mul_inv] using
    (((hc 0).const_mul (2 : ℝ)).mul (hc 1)).mul (hDen.inv hden)


theorem quotA_x (q : Space) (hq : 0 < q 2) :
    fderiv ℝ (fun x : Space => (x 0 ^ 2 - x 1 ^ 2) / (2 * x 2 * modelQ x)) q (sigma 0) =
      (2 * q 0 * (2 * q 2 * modelQ q) - (q 0 ^ 2 - q 1 ^ 2) * (4 * q 2 * q 0)) /
        (2 * q 2 * modelQ q) ^ 2 := by
  have hF := quotA_differentiableAt q hq
  have hg : HasDerivAt (fun s : ℝ => q + s • sigma 0) (sigma 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (sigma 0)).const_add q
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg (by simp)
  have hc (j : Fin 3) : HasDerivAt (fun s : ℝ => (q + s • sigma 0) j)
      ((sigma 0) j) 0 := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hg
  have hQ := (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hD := ((hc 2).const_mul (2 : ℝ)).mul hQ
  have hQpos : 0 < modelQ q := by unfold modelQ; positivity
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hN := ((hc 0).pow 2).sub ((hc 1).pow 2)
  have h2 := hN.div hD (by simpa [modelQ] using hden)
  have heq := h1.unique h2
  simp [Function.comp_def, modelQ, sigma, EuclideanSpace.single_apply] at heq
  exact heq.trans (by unfold modelQ; ring)


theorem quotA_w (q : Space) (hq : 0 < q 2) :
    fderiv ℝ (fun x : Space => (x 0 ^ 2 - x 1 ^ 2) / (2 * x 2 * modelQ x)) q (sigma 1) =
      (-(2 * q 1) * (2 * q 2 * modelQ q) - (q 0 ^ 2 - q 1 ^ 2) * (4 * q 2 * q 1)) /
        (2 * q 2 * modelQ q) ^ 2 := by
  have hF := quotA_differentiableAt q hq
  have hg : HasDerivAt (fun s : ℝ => q + s • sigma 1) (sigma 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (sigma 1)).const_add q
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg (by simp)
  have hc (j : Fin 3) : HasDerivAt (fun s : ℝ => (q + s • sigma 1) j)
      ((sigma 1) j) 0 := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hg
  have hQ := (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hD := ((hc 2).const_mul (2 : ℝ)).mul hQ
  have hQpos : 0 < modelQ q := by unfold modelQ; positivity
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hN := ((hc 0).pow 2).sub ((hc 1).pow 2)
  have h2 := hN.div hD (by simpa [modelQ] using hden)
  have heq := h1.unique h2
  simp [Function.comp_def, modelQ, sigma, EuclideanSpace.single_apply] at heq
  exact heq.trans (by unfold modelQ; ring)


theorem quotB_x (q : Space) (hq : 0 < q 2) :
    fderiv ℝ (fun x : Space => (2 * x 0 * x 1) / (2 * x 2 * modelQ x)) q (sigma 0) =
      (2 * q 1 * (2 * q 2 * modelQ q) - 2 * q 0 * q 1 * (4 * q 2 * q 0)) /
        (2 * q 2 * modelQ q) ^ 2 := by
  have hF := quotB_differentiableAt q hq
  have hg : HasDerivAt (fun s : ℝ => q + s • sigma 0) (sigma 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (sigma 0)).const_add q
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg (by simp)
  have hc (j : Fin 3) : HasDerivAt (fun s : ℝ => (q + s • sigma 0) j)
      ((sigma 0) j) 0 := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hg
  have hQ := (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hD := ((hc 2).const_mul (2 : ℝ)).mul hQ
  have hQpos : 0 < modelQ q := by unfold modelQ; positivity
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hN := ((hc 0).const_mul (2 : ℝ)).mul (hc 1)
  have h2 := hN.div hD (by simpa [modelQ] using hden)
  have heq := h1.unique h2
  simp [Function.comp_def, modelQ, sigma, EuclideanSpace.single_apply] at heq
  exact heq.trans (by unfold modelQ; ring)


theorem quotB_w (q : Space) (hq : 0 < q 2) :
    fderiv ℝ (fun x : Space => (2 * x 0 * x 1) / (2 * x 2 * modelQ x)) q (sigma 1) =
      (2 * q 0 * (2 * q 2 * modelQ q) - 2 * q 0 * q 1 * (4 * q 2 * q 1)) /
        (2 * q 2 * modelQ q) ^ 2 := by
  have hF := quotB_differentiableAt q hq
  have hg : HasDerivAt (fun s : ℝ => q + s • sigma 1) (sigma 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (sigma 1)).const_add q
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg (by simp)
  have hc (j : Fin 3) : HasDerivAt (fun s : ℝ => (q + s • sigma 1) j)
      ((sigma 1) j) 0 := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hg
  have hQ := (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hD := ((hc 2).const_mul (2 : ℝ)).mul hQ
  have hQpos : 0 < modelQ q := by unfold modelQ; positivity
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hN := ((hc 0).const_mul (2 : ℝ)).mul (hc 1)
  have h2 := hN.div hD (by simpa [modelQ] using hden)
  have heq := h1.unique h2
  simp [Function.comp_def, modelQ, sigma, EuclideanSpace.single_apply] at heq
  exact heq.trans (by unfold modelQ; ring)


end Input1StepAPartialsAB066
