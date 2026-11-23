import A3WeakCoordinateMeasure

noncomputable section
namespace KWA3CoordinateCompactIntegral
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetEnergy
open KWA3WeakCoordinateMeasure MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The density of a smooth inverse coordinate change is bounded on each
compact set. The bound is obtained from geometry, not supplied analytically. -/
theorem compact_density_bound (F H : Point → Point)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hH : Continuous H)
    (K : Set Point) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ H '' K, |(fderiv ℝ F q).det| ≤ C := by
  have hc := ContinuousLinearMap.continuous_det.comp
    (hF.continuous_fderiv (by simp))
  obtain ⟨C,hC⟩ := (hK.image hH).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro q hq
  exact (show |(fderiv ℝ F q).det| ≤ C from hC q hq).trans (le_max_left _ _)

/-- A local Lp density after inverse coordinates is bounded by the global
original density. No derivative of an Lp representative is assumed. -/
theorem diffeomorphism_compact_lintegral_bound (F H : Point → Point)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (hleft : Function.LeftInverse H F) (hright : Function.RightInverse H F)
    (hFH : MapsTo F halfSpace halfSpace) (hHH : MapsTo H halfSpace halfSpace)
    (K : Set Point) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Point → ℝ≥0∞,
      (∫⁻ p in K, g (H p) ∂halfSpaceMeasure) ≤
        ENNReal.ofReal C * ∫⁻ q, g q ∂halfSpaceMeasure := by
  obtain ⟨C,hC,hbound⟩ := compact_density_bound F H hF hH.continuous K hK
  refine ⟨C,hC,?_⟩
  intro g
  let f : Point → ℝ≥0∞ := fun q => (F ⁻¹' K).indicator g q
  have he := diffeomorphism_integral H F hF hright hleft hHH hFH f
  have hid : (fun p => f (H p)) = K.indicator (fun p => g (H p)) := by
    funext p
    by_cases hp : p ∈ K <;> simp [f, hp, hright p]
  rw [hid,lintegral_indicator hK.measurableSet] at he
  rw [he]
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal C * g q ∂halfSpaceMeasure := by
      apply lintegral_mono
      intro q
      by_cases hq : F q ∈ K
      · have hmem : q ∈ H '' K := ⟨F q,hq,hleft q⟩
        simp only [f, show q ∈ F ⁻¹' K from hq, Set.indicator_of_mem]
        exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hbound q hmem)) _
      · simp [f,hq]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The compact density bound applies to the literal inverse alignment. -/
theorem inverse_alignment_compact_lintegral_bound (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Point → ℝ≥0∞,
      (∫⁻ p in K, g (Function.invFun (alignment d s) p) ∂halfSpaceMeasure) ≤
        ENNReal.ofReal C * ∫⁻ q, g q ∂halfSpaceMeasure :=
  diffeomorphism_compact_lintegral_bound _ _ hg.2.2.2.2.1 hg.2.2.2.2.2.1
    (Function.leftInverse_invFun hg.2.1.injective)
    (Function.rightInverse_invFun hg.2.1.surjective)
    (KWA3AlignedPullbackSmooth.alignment_maps_halfSpace d s)
    (inverse_maps_halfSpace d s hg) K hK

/-- Vanishing integral errors stay vanishing on every physical compact set. -/
theorem inverse_alignment_compact_lintegral_tendsto_zero (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K)
    (g : ℕ → Point → ℝ≥0∞)
    (ht : Tendsto (fun n => ∫⁻ q, g n q ∂halfSpaceMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p in K, g n (Function.invFun (alignment d s) p)
      ∂halfSpaceMeasure) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := inverse_alignment_compact_lintegral_bound d s hg K hK
  have ht' := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  simp only [mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le _) (fun n => hb (g n))

/-- The squared density of an actual L2 sequence tends to zero in integral. -/
theorem lp_two_error_integral_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → Lp E 2 halfSpaceMeasure) (v : Lp E 2 halfSpaceMeasure)
    (ht : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫⁻ p, ‖u n p - v p‖ₑ ^ (2 : ℕ) ∂halfSpaceMeasure)
      atTop (𝓝 0) := by
  have he (n : ℕ) : (∫⁻ p, ‖u n p - v p‖ₑ ^ (2 : ℕ) ∂halfSpaceMeasure) =
      (ENNReal.ofReal ‖u n - v‖) ^ (2 : ℕ) := by
    have hr := lintegral_rpow_enorm_eq_rpow_eLpNorm'
      (μ := halfSpaceMeasure) (f := fun p => u n p - v p) (q := 2) (by norm_num)
    have hl := eLpNorm_eq_eLpNorm' (μ := halfSpaceMeasure)
      (f := fun p => u n p - v p) (p := 2) (by norm_num) (by norm_num)
    norm_num only [ENNReal.toReal_ofNat] at hl
    rw [← hl] at hr
    have hc : eLpNorm (fun p => u n p - v p) 2 halfSpaceMeasure = ‖u n - v‖ₑ := by
      rw [Lp.enorm_def]
      exact (eLpNorm_congr_ae (Lp.coeFn_sub (u n) v)).symm
    rw [hc, ← ofReal_norm_eq_enorm] at hr
    convert hr using 1 <;> simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast]
  simp_rw [he]
  have hn := (tendsto_norm_sub_self v).comp ht
  have ho := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn
  have hp := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp ho
  simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hp

/-- L2 convergence transports to local L2 convergence through actual inverse
alignment. This is a quantitative distributional transport input, beyond
almost-everywhere convergence. -/
theorem inverse_alignment_local_l2_tendsto {E : Type*} [NormedAddCommGroup E]
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (K : Set Point) (hK : IsCompact K)
    (u : ℕ → Lp E 2 halfSpaceMeasure) (v : Lp E 2 halfSpaceMeasure)
    (ht : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫⁻ p in K,
      ‖u n (Function.invFun (alignment d s) p) -
        v (Function.invFun (alignment d s) p)‖ₑ ^ (2 : ℕ) ∂halfSpaceMeasure)
      atTop (𝓝 0) :=
  inverse_alignment_compact_lintegral_tendsto_zero d s hg K hK
    (fun n p => ‖u n p - v p‖ₑ ^ (2 : ℕ)) (lp_two_error_integral_tendsto_zero u v ht)

end KWA3CoordinateCompactIntegral
