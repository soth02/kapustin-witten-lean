import Input1DiskSquareTransfer1579
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1HiggsTDeriv063

/-- The t-profile 1/(2 t (a + (4/3) t^2)) of the model Higgs field, a = x^2 + w^2. -/
noncomputable def hprof (a t : ℝ) : ℝ := 1 / (2 * t * (a + 4/3 * t ^ 2))

/-- d/dt hprof = 2 alpha hprof with alpha = -(a + 4 t^2)/(2 t (a + (4/3) t^2)). -/
theorem hprof_hasDerivAt (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    HasDerivAt (hprof a) (2 * (-((a + 4 * t ^ 2) / (2 * t * (a + 4/3 * t ^ 2)))) *
      hprof a t) t := by
  have hQ : 0 < a + 4/3 * t ^ 2 := by positivity
  have hD : HasDerivAt (fun y : ℝ => 2 * y * (a + 4/3 * y ^ 2))
      (2 * 1 * (a + 4/3 * t ^ 2) + 2 * t * (4/3 * ((2 : ℕ) * t ^ (2 - 1)))) t :=
    ((hasDerivAt_id' t).const_mul 2).mul (((hasDerivAt_pow 2 t).const_mul (4/3)).const_add a)
  have hne : 2 * t * (a + 4/3 * t ^ 2) ≠ 0 := by positivity
  have h := (hasDerivAt_const t (1 : ℝ)).div hD hne
  unfold hprof
  convert h using 1
  field_simp
  ring

/-- Coordinates of the line through q in the sigma 2 direction. -/
theorem line_coord (q : Space) (s : ℝ) :
    (q + s • sigma 2) 0 = q 0 ∧ (q + s • sigma 2) 1 = q 1 ∧
      (q + s • sigma 2) 2 = q 2 + s := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sigma, EuclideanSpace.single_apply, Fin.ext_iff]

/-- Along the t-line, every non-alpha component is a constant times the profile. -/
theorem higgs_line (q : Space) (i j : Fin 3) (hi : i ≠ 2) :
    ∃ K : ℝ, ∀ s : ℝ, modelHiggs (q + s • sigma 2) i j =
      K * hprof (q 0 ^ 2 + q 1 ^ 2) (q 2 + s) := by
  have hi01 : i = 0 ∨ i = 1 := by revert hi; fin_cases i <;> decide
  rcases hi01 with rfl | rfl <;> fin_cases j
  · refine ⟨-(q 0 ^ 2 - q 1 ^ 2), fun s => ?_⟩
    obtain ⟨h0, h1, h2⟩ := line_coord q s
    have hD : 2 * (q + s • sigma 2) 2 * modelQ (q + s • sigma 2) =
        2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) := by
      simp only [modelQ, h0, h1, h2]
    simp only [modelHiggs, hprof, hD]
    generalize 2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) = D
    simp [sigma, EuclideanSpace.single_apply, h0, h1] <;> ring
  · refine ⟨-(2 * q 0 * q 1), fun s => ?_⟩
    obtain ⟨h0, h1, h2⟩ := line_coord q s
    have hD : 2 * (q + s • sigma 2) 2 * modelQ (q + s • sigma 2) =
        2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) := by
      simp only [modelQ, h0, h1, h2]
    simp only [modelHiggs, hprof, hD]
    generalize 2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) = D
    simp [sigma, EuclideanSpace.single_apply, h0, h1] <;> ring
  · refine ⟨0, fun s => ?_⟩
    simp [modelHiggs, sigma, EuclideanSpace.single_apply]
  · refine ⟨2 * q 0 * q 1, fun s => ?_⟩
    obtain ⟨h0, h1, h2⟩ := line_coord q s
    have hD : 2 * (q + s • sigma 2) 2 * modelQ (q + s • sigma 2) =
        2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) := by
      simp only [modelQ, h0, h1, h2]
    simp only [modelHiggs, hprof, hD]
    generalize 2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) = D
    simp [sigma, EuclideanSpace.single_apply, h0, h1] <;> ring
  · refine ⟨-(q 0 ^ 2 - q 1 ^ 2), fun s => ?_⟩
    obtain ⟨h0, h1, h2⟩ := line_coord q s
    have hD : 2 * (q + s • sigma 2) 2 * modelQ (q + s • sigma 2) =
        2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) := by
      simp only [modelQ, h0, h1, h2]
    simp only [modelHiggs, hprof, hD]
    generalize 2 * (q 2 + s) * (q 0 ^ 2 + q 1 ^ 2 + 4/3 * (q 2 + s) ^ 2) = D
    simp [sigma, EuclideanSpace.single_apply, h0, h1] <;> ring
  · refine ⟨0, fun s => ?_⟩
    simp [modelHiggs, sigma, EuclideanSpace.single_apply]

/-- Differentiability of every non-alpha component at a point with t > 0. -/
theorem higgs_differentiableAt (q : Space) (hq : 0 < q 2) (i j : Fin 3) (hi : i ≠ 2) :
    DifferentiableAt ℝ (fun x : Space => modelHiggs x i j) q := by
  have hc : ∀ k : Fin 3, DifferentiableAt ℝ (fun x : Space => x k) q := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hQd : DifferentiableAt ℝ (fun x : Space => modelQ x) q :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))
  have hDen : DifferentiableAt ℝ (fun x : Space => 2 * x 2 * modelQ x) q :=
    ((hc 2).const_mul (2 : ℝ)).mul hQd
  have hQpos : 0 < modelQ q := by unfold modelQ; positivity
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hA : DifferentiableAt ℝ
      (fun x : Space => (x 0 ^ 2 - x 1 ^ 2) / (2 * x 2 * modelQ x)) q :=
      by simpa only [div_eq_mul_inv] using (((hc 0).pow 2).sub ((hc 1).pow 2)).mul (hDen.inv hden)
  have hB : DifferentiableAt ℝ
      (fun x : Space => (2 * x 0 * x 1) / (2 * x 2 * modelQ x)) q :=
    by simpa only [div_eq_mul_inv] using (((hc 0).const_mul (2 : ℝ)).mul (hc 1)).mul (hDen.inv hden)
  have hi01 : i = 0 ∨ i = 1 := by revert hi; fin_cases i <;> decide
  rcases hi01 with rfl | rfl
  · have hV : DifferentiableAt ℝ (fun x : Space =>
        -((x 0 ^ 2 - x 1 ^ 2) / (2 * x 2 * modelQ x)) • sigma 0
          - ((2 * x 0 * x 1) / (2 * x 2 * modelQ x)) • sigma 1) q :=
      (hA.neg.smul_const _).sub (hB.smul_const _)
    exact (differentiableAt_piLp 2).mp hV j
  · have hV : DifferentiableAt ℝ (fun x : Space =>
        ((2 * x 0 * x 1) / (2 * x 2 * modelQ x)) • sigma 0
          - ((x 0 ^ 2 - x 1 ^ 2) / (2 * x 2 * modelQ x)) • sigma 1) q :=
      (hB.smul_const _).sub (hA.smul_const _)
    exact (differentiableAt_piLp 2).mp hV j

theorem higgs_tderiv (q : Space) (hq : 0 < q 2) (i j : Fin 3) (hi : i ≠ 2) :
    DifferentiableAt ℝ (fun x : Space => modelHiggs x i j) q ∧
      fderiv ℝ (fun x : Space => modelHiggs x i j) q (sigma 2) =
        2 * modelHiggs q 2 2 * modelHiggs q i j := by
  have hF := higgs_differentiableAt q hq i j hi
  refine ⟨hF, ?_⟩
  obtain ⟨K, hK⟩ := higgs_line q i j hi
  set a : ℝ := q 0 ^ 2 + q 1 ^ 2 with ha_def
  have ha : 0 ≤ a := by positivity
  -- chain rule along the line s ↦ q + s • sigma 2
  have hγ : HasDerivAt (fun s : ℝ => q + s • sigma 2) (sigma 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (sigma 2)).const_add q
  have h1 : HasDerivAt ((fun x : Space => modelHiggs x i j) ∘ fun s : ℝ => q + s • sigma 2)
      (fderiv ℝ (fun x : Space => modelHiggs x i j) q (sigma 2)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have hfun : ((fun x : Space => modelHiggs x i j) ∘ fun s : ℝ => q + s • sigma 2) =
      fun s : ℝ => K * hprof a (q 2 + s) := by
    funext s; exact hK s
  rw [hfun] at h1
  have h2 : HasDerivAt (fun s : ℝ => K * hprof a (q 2 + s))
      (K * (2 * (-((a + 4 * (q 2 + 0) ^ 2) / (2 * (q 2 + 0) * (a + 4/3 * (q 2 + 0) ^ 2)))) *
        hprof a (q 2 + 0))) 0 :=
    ((hprof_hasDerivAt a (q 2 + 0) ha (by simpa using hq)).comp_const_add (q 2) 0).const_mul K
  rw [h1.unique h2]
  have hq0 : modelHiggs q i j = K * hprof a (q 2 + 0) := by
    have := hK 0; simpa using this
  have hal : modelHiggs q 2 2 = -((a + 4 * q 2 ^ 2) / (2 * q 2 * (a + 4/3 * q 2 ^ 2))) := by
    simp [modelHiggs, modelQ, sigma, EuclideanSpace.single_apply, ha_def]
  rw [hq0, hal]
  simp only [add_zero]
  ring

end Input1HiggsTDeriv063
