import Consumer341

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace KWPrincipalIBP345
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx612 KWA3StaticSlices
open KWPairPrincipal314 KWPairIBP336 KWCoordinates338 KWA3TransverseSymmetry

/-- The literal Decomposition333 derivative body; no failed module is imported. -/
noncomputable def delta (j : Fin 3) (v : X3 → CValue) (x : X3) : CValue :=
  complexify
    (fun r k => spatialCoordDeriv (fun q => (v q (r,k)).re) x j)
    (fun r k => spatialCoordDeriv (fun q => (v q (r,k)).im) x j)

@[simp] theorem delta_apply (j : Fin 3) (v : X3 → CValue) (x : X3)
    (a : Fin 8 × Fin 3) : delta j v x a = cderiv j (fun q => v q a) x := rfl

theorem coord_smooth (v : testSpace) (a : Fin 8 × Fin 3) :
    ContDiff ℝ ∞ (fun x => v.val x a) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) a).contDiff.comp v.property.1

theorem coord_compact (v : testSpace) (a : Fin 8 × Fin 3) :
    HasCompactSupport (fun x => v.val x a) :=
  v.property.2.1.comp_left (g := fun z : CValue => z a) (by simp)

/-- All three premises needed at every actual coordinate pair, for volume. -/
theorem coord_integrable (v w : testSpace) (j : Fin 3) (a b : Fin 8 × Fin 3) :
    Integrable (fun x => conj (cderiv j (fun q => v.val q a) x) * w.val x b) ∧
    Integrable (fun x => conj (v.val x a) * cderiv j (fun q => w.val q b) x) ∧
    Integrable (fun x => conj (v.val x a) * w.val x b) :=
  complex_scalar_integrable _ _ j (coord_smooth v a) (coord_smooth w b) (coord_compact v a)

theorem coord_ibp (v w : testSpace) (j : Fin 3) (a b : Fin 8 × Fin 3) :
    (∫ x, conj (delta j v.val x a) * w.val x b) =
      -(∫ x, conj (v.val x a) * delta j w.val x b) :=
  KWComplexIBP341Consumer.coordinates v w j a b

/-- Real constant principal coefficients act on the same colour slot. -/
theorem principal_apply (j : Fin 3) (z : CValue) (a : Fin 8 × Fin 3) :
    principal j z a = ∑ s : Fin 8, (spatialSymbol j a.1 s : ℂ) * z (s,a.2) := by
  rw [principal_real_symbol]
  apply Complex.ext <;>
    simp [complexify, matrixAction, reSlots, imSlots, Complex.mul_re, Complex.mul_im]

theorem principal_zero (j : Fin 3) : principal j (0 : CValue) = 0 := by
  apply PiLp.ext
  intro a
  simp [principal_apply]

theorem inner_coordinates (z w : CValue) :
    ⟪z,w⟫_ℂ = ∑ a : Fin 8 × Fin 3, conj (z a) * w a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', mul_comm]

theorem inner_matrix (j : Fin 3) (z w : CValue) :
    ⟪z,principal j w⟫_ℂ = ∑ a : Fin 8 × Fin 3, ∑ s : Fin 8,
      (conj (z a) * w (s,a.2)) * (spatialSymbol j a.1 s : ℂ) := by
  classical
  simp only [inner_coordinates, principal_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem weighted_left_integrable (v w : testSpace) (j : Fin 3)
    (a : Fin 8 × Fin 3) (s : Fin 8) :
    Integrable (fun x => (conj (delta j v.val x a) * w.val x (s,a.2)) *
      (spatialSymbol j a.1 s : ℂ)) :=
  (coord_integrable v w j a (s,a.2)).1.mul_const _

theorem weighted_right_integrable (v w : testSpace) (j : Fin 3)
    (a : Fin 8 × Fin 3) (s : Fin 8) :
    Integrable (fun x => (conj (v.val x a) * delta j w.val x (s,a.2)) *
      (spatialSymbol j a.1 s : ℂ)) :=
  (coord_integrable v w j a (s,a.2)).2.1.mul_const _

theorem weighted_ibp (v w : testSpace) (j : Fin 3)
    (a : Fin 8 × Fin 3) (s : Fin 8) :
    (∫ x, (conj (delta j v.val x a) * w.val x (s,a.2)) *
      (spatialSymbol j a.1 s : ℂ)) =
    -(∫ x, (conj (v.val x a) * delta j w.val x (s,a.2)) *
      (spatialSymbol j a.1 s : ℂ)) := by
  rw [integral_mul_const, integral_mul_const, coord_ibp]
  ring

/-- Finite coefficient assembly, with the IBP minus sign still visible. -/
theorem matrix_ibp (v w : testSpace) (j : Fin 3) :
    (∫ x, ⟪delta j v.val x,principal j (w.val x)⟫_ℂ) =
      -(∫ x, ⟪v.val x,principal j (delta j w.val x)⟫_ℂ) := by
  classical
  simp only [inner_matrix]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _
      (fun s _ => weighted_left_integrable v w j a s)),
    integral_finset_sum _ (fun a _ => integrable_finset_sum _
      (fun s _ => weighted_right_integrable v w j a s)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun s _ => weighted_left_integrable v w j a s),
    integral_finset_sum _ (fun s _ => weighted_right_integrable v w j a s),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  exact weighted_ibp v w j a s

theorem principal_volume_pairing (v w : testSpace) (j : Fin 3) :
    (∫ x, ⟪principal j (delta j v.val x),w.val x⟫_ℂ) =
      ∫ x, ⟪v.val x,principal j (delta j w.val x)⟫_ℂ := by
  simp_rw [principal_skew]
  rw [integral_neg, matrix_ibp, neg_neg]

theorem delta_eq_fderiv (j : Fin 3) (v : testSpace) (x : X3) :
    delta j v.val x = fderiv ℝ v.val x (Pi.single j 1) := by
  apply PiLp.ext
  intro rk
  have hv := (v.property.1.differentiable (by simp) x).hasFDerivAt
  have hr : fderiv ℝ (fun q => (v.val q rk).re) x (Pi.single j 1) =
      (fderiv ℝ v.val x (Pi.single j 1) rk).re := by
    have h := (Complex.reCLM.hasFDerivAt.comp x
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).hasFDerivAt.comp x hv)).fderiv
    exact congrArg (fun L : X3 →L[ℝ] ℝ => L (Pi.single j 1)) h
  have hi : fderiv ℝ (fun q => (v.val q rk).im) x (Pi.single j 1) =
      (fderiv ℝ v.val x (Pi.single j 1) rk).im := by
    have h := (Complex.imCLM.hasFDerivAt.comp x
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).hasFDerivAt.comp x hv)).fderiv
    exact congrArg (fun L : X3 →L[ℝ] ℝ => L (Pi.single j 1)) h
  apply Complex.ext
  · simpa [delta, complexify] using
      (spatial_eq_fderiv _ x j ((real_coord_smooth v rk).differentiable (by simp) x)).trans hr
  · simpa [delta, complexify] using
      (spatial_eq_fderiv _ x j ((imag_coord_smooth v rk).differentiable (by simp) x)).trans hi

theorem delta_support (j : Fin 3) (v : testSpace) :
    tsupport (delta j v.val) ⊆ tsupport v.val := by
  classical
  apply closure_minimal _ (isClosed_tsupport v.val)
  intro x hx
  by_contra hn
  have he := fderiv_of_not_mem_tsupport (𝕜 := ℝ) hn
  change delta j v.val x ≠ 0 at hx
  rw [delta_eq_fderiv j v x, he] at hx
  exact hx (by simp)

theorem delta_compact (j : Fin 3) (v : testSpace) : HasCompactSupport (delta j v.val) :=
  IsCompact.of_isClosed_subset v.property.2.1 (isClosed_tsupport _) (delta_support j v)

theorem delta_face (j : Fin 3) (v : testSpace) (x : X3) (hx : x 2 ≤ 0) :
    delta j v.val x = 0 := by
  by_contra hn
  exact (not_lt_of_ge hx) (v.property.2.2 (delta_support j v (subset_closure hn)))

theorem restrict_eq_volume (F : X3 → ℂ) (hF : ∀ x, x 2 ≤ 0 → F x = 0) :
    (∫ x, F x ∂muX) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact hF x (le_of_not_gt hx)

theorem left_transfer (v w : testSpace) (j : Fin 3) :
    (∫ x, ⟪principal j (delta j v.val x),w.val x⟫_ℂ ∂muX) =
      ∫ x, ⟪principal j (delta j v.val x),w.val x⟫_ℂ :=
  restrict_eq_volume _ (fun x hx => by rw [delta_face j v x hx, principal_zero]; simp)

theorem right_transfer (v w : testSpace) (j : Fin 3) :
    (∫ x, ⟪v.val x,principal j (delta j w.val x)⟫_ℂ ∂muX) =
      ∫ x, ⟪v.val x,principal j (delta j w.val x)⟫_ℂ :=
  restrict_eq_volume _ (fun x hx => by rw [delta_face j w x hx, principal_zero]; simp)

/-- The exact integrated principal child for INPUT2-R5-CORE-PAIRING-Lean. -/
theorem principal_pairing (v w : testSpace) (j : Fin 3) :
    (∫ x, ⟪principal j (delta j v.val x),w.val x⟫_ℂ ∂muX) =
      ∫ x, ⟪v.val x,principal j (delta j w.val x)⟫_ℂ ∂muX := by
  rw [left_transfer, right_transfer]
  exact principal_volume_pairing v w j

end KWPrincipalIBP345
