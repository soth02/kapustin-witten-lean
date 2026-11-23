import Input2WholeBallAmbientPolar229
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
noncomputable section
namespace Input2CurryComplexCompatibility925
abbrev Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
noncomputable def sigma : Measure Sigma :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
    {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
abbrev K := Lp CValue 2 sigma
abbrev M := Lp CValue 2 ((volume : Measure ℝ).prod sigma)
abbrev L := Lp K 2 (volume : Measure ℝ)

/-- Accepted923 PROOF.md §5 Lemma U: the fibre law determines the radial class.
No linearity is used. -/
theorem fibre_unique (f : ℝ × Sigma → CValue) (Φ₁ Φ₂ : L)
    (h₁ : ∀ᵐ R ∂(volume : Measure ℝ),
      (((Φ₁ : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma] (fun omega => f (R, omega)))
    (h₂ : ∀ᵐ R ∂(volume : Measure ℝ),
      (((Φ₂ : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma] (fun omega => f (R, omega))) :
    Φ₁ = Φ₂ := by
  apply Lp.ext
  filter_upwards [h₁, h₂] with R hR₁ hR₂
  exact Lp.ext (hR₁.trans hR₂.symm)

/-- Accepted923 PROOF.md §5 Lemma F: forward Fubini only (product a.e. to nested a.e.). -/
theorem fibre_of_ae_prod (f₁ f₂ : ℝ × Sigma → CValue)
    (h : f₁ =ᵐ[(volume : Measure ℝ).prod sigma] f₂) :
    ∀ᵐ R ∂(volume : Measure ℝ),
      (fun omega => f₁ (R, omega)) =ᵐ[sigma] (fun omega => f₂ (R, omega)) := by
  haveI : IsFiniteMeasure sigma := by
    unfold sigma
    infer_instance
  exact Measure.ae_ae_of_ae_prod h

/-- Accepted923 PROOF.md §5 Lemma Hc: both sides satisfy the fibre law of `a • F₀`. -/
theorem curry_smul (C : M →ₗᵢ[ℝ] L)
    (hC : ∀ F : M, ∀ᵐ R ∂(volume : Measure ℝ),
      (((C F : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma]
        (fun omega => (F : ℝ × Sigma → CValue) (R, omega)))
    (a : ℂ) (F : M) : C (a • F) = a • C F := by
  apply fibre_unique (fun z => a • (F : ℝ × Sigma → CValue) z)
  · have hM := fibre_of_ae_prod _ _ (Lp.coeFn_smul a F)
    filter_upwards [hC (a • F), hM] with R hR hMR
    exact hR.trans hMR
  · have hL : ((a • C F : L) : ℝ → K) =ᵐ[(volume : Measure ℝ)] a • ((C F : L) : ℝ → K) :=
      Lp.coeFn_smul a (C F)
    filter_upwards [hC F, hL] with R hR hLR
    rw [hLR, Pi.smul_apply]
    filter_upwards [Lp.coeFn_smul a ((C F : ℝ → K) R), hR] with omega h1 h2
    rw [h1, Pi.smul_apply, h2]

theorem complex_curry_of_real (C : M →ₗᵢ[ℝ] L)
    (hC : ∀ F : M, ∀ᵐ R ∂(volume : Measure ℝ),
      (((C F : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma]
        (fun omega => (F : ℝ × Sigma → CValue) (R, omega))) :
    ∃ D : M →ₗᵢ[ℂ] L, (∀ F : M, D F = C F) ∧
      (∀ F : M, ∀ᵐ R ∂(volume : Measure ℝ),
        (((D F : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma]
          (fun omega => (F : ℝ × Sigma → CValue) (R, omega))) := by
  refine ⟨{ toFun := fun F => C F
            map_add' := fun F G => C.map_add F G
            map_smul' := fun a F => curry_smul C hC a F
            norm_map' := fun F => C.norm_map F }, fun F => rfl, ?_⟩
  intro F
  exact hC F
end Input2CurryComplexCompatibility925
