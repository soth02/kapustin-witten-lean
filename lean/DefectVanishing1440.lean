import GreenDefect1437

set_option autoImplicit false

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace Input2DefectVanish422

theorem defect_lintegral_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {a c : ℝ} (A B A' : ℝ → F →L[ℝ] F) (v v' : ℝ → F) (μ : ℂ)
    (hAd : ∀ b ∈ Set.Ioo a c, HasDerivAt A (A' b) b)
    (hvd : ∀ b ∈ Set.Ioo a c, HasDerivAt v (v' b) b)
    (hA : ∀ b ∈ Set.Ioo a c, ∀ x y : F, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ)
    (hB : ∀ b ∈ Set.Ioo a c, ∀ x : F, ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ)
    (heq : ∀ b ∈ Set.Ioo a c, A b (v' b) + B b (v b) = μ • v b)
    (hμ : μ.im ≠ 0)
    (χ : ℕ → ℝ → ℝ) (hχ : ∀ n, ContDiff ℝ 1 (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχs : ∀ n, tsupport (χ n) ⊆ Set.Ioo a c) (hχ0 : ∀ n t, 0 ≤ χ n t)
    (hχ1 : ∀ t ∈ Set.Ioo a c, Tendsto (fun n => χ n t) atTop (nhds 1))
    (hshell : Tendsto (fun n => ∫ t, ((deriv (χ n) t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ)
      atTop (nhds 0)) :
    ∫⁻ t in Set.Ioo a c, ENNReal.ofReal (‖v t‖ ^ 2) = 0 := by
  -- (2) the real cutoff-weighted energy densities
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun n t => χ n t * ‖v t‖ ^ 2 := ⟨_, rfl⟩
  have hfn : ∀ n, f n = fun t => χ n t * ‖v t‖ ^ 2 := fun n => by rw [hf]
  -- (4) each f n is continuous on all of ℝ, compactly supported, integrable and nonnegative
  have hfc : ∀ n, Continuous (f n) := by
    intro n
    rw [hfn n]
    refine ContinuousOn.continuous_of_tsupport_subset ?_ isOpen_Ioo
      (tsupport_mul_subset_left.trans (hχs n))
    intro t ht
    exact (((hχ n).continuous.continuousAt).mul
      (((hvd t ht).continuousAt.norm).pow 2)).continuousWithinAt
  have hfcs : ∀ n, HasCompactSupport (f n) := by
    intro n
    rw [hfn n]
    exact (hχc n).mul_right (f' := fun t => ‖v t‖ ^ 2)
  have hfi : ∀ n, Integrable (f n) := fun n =>
    (hfc n).integrable_of_hasCompactSupport (hfcs n)
  have hf0 : ∀ n t, 0 ≤ f n t := by
    intro n t
    rw [hfn n]
    exact mul_nonneg (hχ0 n t) (sq_nonneg _)
  -- (2) the left side of the Green identity is (conj μ - μ) * ∫ f n
  have hL : ∀ n, ∫ t, ((χ n t : ℝ) : ℂ) * ((starRingEnd ℂ μ - μ) * ⟪v t, v t⟫_ℂ)
      = (starRingEnd ℂ μ - μ) * ((∫ t, f n t : ℝ) : ℂ) := by
    intro n
    have hpt : ∀ t, ((χ n t : ℝ) : ℂ) * ((starRingEnd ℂ μ - μ) * ⟪v t, v t⟫_ℂ)
        = (starRingEnd ℂ μ - μ) * ((f n t : ℝ) : ℂ) := by
      intro t
      have hn : ⟪v t, v t⟫_ℂ = ((‖v t‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v t)
      rw [hn, hfn n]
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_complex_ofReal]
  -- (1) the accepted Green defect identity, cutoff by cutoff
  have hGreen : ∀ n, (starRingEnd ℂ μ - μ) * ((∫ t, f n t : ℝ) : ℂ)
      = ∫ t, ((deriv (χ n) t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ := by
    intro n
    rw [← hL n]
    exact Input2GreenDefect418.green_defect_identity A B A' v v' μ hAd hvd hA hB heq
      (χ n) (hχ n) (hχc n) (hχs n)
  -- (3) conj μ - μ ≠ 0 and the real integrals tend to 0
  have hne : starRingEnd ℂ μ - μ ≠ 0 := by
    intro h
    apply hμ
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    linarith
  have hT : Tendsto (fun n => ((∫ t, f n t : ℝ) : ℂ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n => (starRingEnd ℂ μ - μ) * ((∫ t, f n t : ℝ) : ℂ))
        atTop (nhds 0) := hshell.congr (fun n => (hGreen n).symm)
    have h2 := h1.const_mul (starRingEnd ℂ μ - μ)⁻¹
    rw [mul_zero] at h2
    refine h2.congr (fun n => ?_)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hTr : Tendsto (fun n => ∫ t, f n t) atTop (nhds 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp hT
    simpa using h
  have hTe : Tendsto (fun n => ∫⁻ t, ENNReal.ofReal (f n t)) atTop (nhds 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hTr
    rw [ENNReal.ofReal_zero] at h
    refine h.congr (fun n => ?_)
    exact ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall (hf0 n))
  -- (5) Fatou on the restricted measure
  have hpt : ∀ t ∈ Set.Ioo a c, Tendsto (fun n => ENNReal.ofReal (f n t)) atTop
      (nhds (ENNReal.ofReal (‖v t‖ ^ 2))) := by
    intro t ht
    have h := (hχ1 t ht).mul_const (‖v t‖ ^ 2)
    rw [one_mul] at h
    have h' := (ENNReal.continuous_ofReal.tendsto _).comp h
    refine h'.congr (fun n => ?_)
    simp only [Function.comp, hfn n]
  have hmeas : ∀ n, Measurable (fun t => ENNReal.ofReal (f n t)) := fun n =>
    ENNReal.measurable_ofReal.comp (hfc n).measurable
  refine le_antisymm ?_ (zero_le _)
  calc ∫⁻ t in Set.Ioo a c, ENNReal.ofReal (‖v t‖ ^ 2)
      = ∫⁻ t in Set.Ioo a c, liminf (fun n => ENNReal.ofReal (f n t)) atTop := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        exact Eventually.of_forall (fun t ht => ((hpt t ht).liminf_eq).symm)
    _ ≤ liminf (fun n => ∫⁻ t in Set.Ioo a c, ENNReal.ofReal (f n t)) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ liminf (fun n => ∫⁻ t, ENNReal.ofReal (f n t)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => setLIntegral_le_lintegral _ _)
    _ = 0 := hTe.liminf_eq

end Input2DefectVanish422
