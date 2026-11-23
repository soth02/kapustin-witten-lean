import A3CoordinateCompactIntegral

noncomputable section
namespace KWA3CoordinateLocalL2
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetEnergy
open KWA3WeakCoordinateMeasure KWA3CoordinateCompactIntegral MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every continuous row on a physical compact set gives a bounded
coefficient-weighted inverse-coordinate L2 integral. -/
theorem compact_row_integral_bound (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K)
    (a : Point → E →L[ℝ] ℝ) (ha : Continuous a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Point → E,
      (∫⁻ p in K, ‖a p (f (Function.invFun (alignment d s) p))‖ₑ ^ (2 : ℕ)
        ∂halfSpaceMeasure) ≤ C * ∫⁻ q, ‖f q‖ₑ ^ (2 : ℕ) ∂halfSpaceMeasure := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨D,hD,hdb⟩ := inverse_alignment_compact_lintegral_bound d s hg K hK
  refine ⟨ENNReal.ofReal B ^ (2 : ℕ) * ENNReal.ofReal D, ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top, ?_⟩
  intro f
  calc
    _ ≤ ∫⁻ p in K, (ENNReal.ofReal B ^ (2 : ℕ)) *
        ‖f (Function.invFun (alignment d s) p)‖ₑ ^ (2 : ℕ) ∂halfSpaceMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      have hn : ‖a p (f (Function.invFun (alignment d s) p))‖ ≤
          B * ‖f (Function.invFun (alignment d s) p)‖ :=
        ((a p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg _))
      have he := ENNReal.ofReal_le_ofReal hn
      rw [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm_eq_enorm,
        ofReal_norm_eq_enorm] at he
      simpa only [mul_pow] using pow_le_pow_left' he 2
    _ = (ENNReal.ofReal B ^ (2 : ℕ)) *
        (∫⁻ p in K, ‖f (Function.invFun (alignment d s) p)‖ₑ ^ (2 : ℕ)
          ∂halfSpaceMeasure) := lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ ≤ (ENNReal.ofReal B ^ (2 : ℕ)) *
        (ENNReal.ofReal D * ∫⁻ q, ‖f q‖ₑ ^ (2 : ℕ) ∂halfSpaceMeasure) :=
      mul_le_mul_left' (hdb _) _
    _ = _ := by rw [mul_assoc]

/-- Actual local L2 membership of any continuous row of the inverse pullback. -/
theorem compact_row_memLp (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K)
    (a : Point → E →L[ℝ] ℝ) (ha : Continuous a)
    (f : Point → E) (hf : MemLp f 2 halfSpaceMeasure) :
    MemLp (fun p => a p (f (Function.invFun (alignment d s) p))) 2
      (halfSpaceMeasure.restrict K) := by
  refine ⟨?_, ?_⟩
  · have he : Continuous (fun z : (E →L[ℝ] ℝ) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (he.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk
      (hf.1.comp_quasiMeasurePreserving (inverse_alignment_nonsingular d s hg)))).restrict
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    obtain ⟨C,hC,hb⟩ := compact_row_integral_bound d s hg K hK a ha
    apply lt_of_le_of_lt (hb f)
    apply ENNReal.mul_lt_top hC.lt_top
    have ht := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (μ := halfSpaceMeasure) (f := f) (p := 2) (by norm_num) (by norm_num)).mp hf.2
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using ht

/-- Strong L2 convergence remains strong locally after every continuous
coefficient row of the actual inverse coordinate map. -/
theorem compact_row_error_tendsto (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K)
    (a : Point → E →L[ℝ] ℝ) (ha : Continuous a)
    (u : ℕ → Lp E 2 halfSpaceMeasure) (v : Lp E 2 halfSpaceMeasure)
    (ht : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫⁻ p in K,
      ‖a p (u n (Function.invFun (alignment d s) p)) -
        a p (v (Function.invFun (alignment d s) p))‖ₑ ^ (2 : ℕ) ∂halfSpaceMeasure)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := compact_row_integral_bound d s hg K hK a ha
  have hb' n := hb (fun p => u n p - v p)
  simp only [map_sub] at hb'
  have ht' := ENNReal.Tendsto.const_mul (lp_two_error_integral_tendsto_zero u v ht)
    (Or.inr hC)
  simp only [mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le _) hb'

/-- Squared-error integral convergence is genuine strong L2 convergence of
these actual representatives, with their membership witnesses explicit. -/
theorem toLp_tendsto_of_square_error {μ : Measure Point}
    (f : ℕ → Point → ℝ) (g : Point → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun n => ∫⁻ p, ‖f n p - g p‖ₑ ^ (2 : ℕ) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hg]
  have he (n : ℕ) : eLpNorm (fun p => (hf n).toLp (f n) p - g p) 2 μ =
      (∫⁻ p, ‖f n p - g p‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / (2 : ℝ)) := by
    have hae : (fun p => (hf n).toLp (f n) p - g p) =ᵐ[μ] (fun p => f n p - g p) := by
      filter_upwards [(hf n).coeFn_toLp] with p hp
      rw [hp]
    rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hp := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp ht
  have hz : (0 : ℝ≥0∞) ^ (1 / (2 : ℝ)) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  rw [hz] at hp
  change Tendsto (fun n => eLpNorm (fun p => (hf n).toLp (f n) p - g p) 2 μ) atTop (𝓝 0)
  simp_rw [he]
  exact hp

/-- Fully packaged local strong L2 convergence for continuous physical rows. -/
theorem compact_row_toLp_tendsto (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K)
    (a : Point → E →L[ℝ] ℝ) (ha : Continuous a)
    (u : ℕ → Lp E 2 halfSpaceMeasure) (v : Lp E 2 halfSpaceMeasure)
    (ht : Tendsto u atTop (𝓝 v)) :
    ∃ hv : MemLp (fun p => a p (v (Function.invFun (alignment d s) p))) 2
        (halfSpaceMeasure.restrict K),
    ∃ hu : ∀ n, MemLp (fun p => a p (u n (Function.invFun (alignment d s) p))) 2
        (halfSpaceMeasure.restrict K),
    Tendsto (fun n => (hu n).toLp (fun p => a p (u n (Function.invFun (alignment d s) p))))
      atTop (𝓝 (hv.toLp (fun p => a p (v (Function.invFun (alignment d s) p))))) := by
  let hv := compact_row_memLp d s hg K hK a ha v (Lp.memLp v)
  let hu := fun n => compact_row_memLp d s hg K hK a ha (u n) (Lp.memLp (u n))
  refine ⟨hv,hu,?_⟩
  exact toLp_tendsto_of_square_error _ _ hu hv
    (compact_row_error_tendsto d s hg K hK a ha u v ht)

end KWA3CoordinateLocalL2
