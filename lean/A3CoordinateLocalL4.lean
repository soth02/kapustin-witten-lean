import A3CoordinateCompactIntegral

noncomputable section
namespace KWA3CoordinateLocalL4
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetEnergy
open KWA3WeakCoordinateMeasure KWA3CoordinateCompactIntegral MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Every continuous row on a physical compact set gives a bounded
coefficient-weighted inverse-coordinate L4 integral. -/
theorem compact_row_integral_bound (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K)
    (a : Point → E →L[ℝ] G) (ha : Continuous a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Point → E,
      (∫⁻ p in K, ‖a p (f (Function.invFun (alignment d s) p))‖ₑ ^ (4 : ℕ)
        ∂halfSpaceMeasure) ≤ C * ∫⁻ q, ‖f q‖ₑ ^ (4 : ℕ) ∂halfSpaceMeasure := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨D,hD,hdb⟩ := inverse_alignment_compact_lintegral_bound d s hg K hK
  refine ⟨ENNReal.ofReal B ^ (4 : ℕ) * ENNReal.ofReal D, ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top, ?_⟩
  intro f
  calc
    _ ≤ ∫⁻ p in K, (ENNReal.ofReal B ^ (4 : ℕ)) *
        ‖f (Function.invFun (alignment d s) p)‖ₑ ^ (4 : ℕ) ∂halfSpaceMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      have hn : ‖a p (f (Function.invFun (alignment d s) p))‖ ≤
          B * ‖f (Function.invFun (alignment d s) p)‖ :=
        ((a p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg _))
      have he := ENNReal.ofReal_le_ofReal hn
      rw [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm_eq_enorm,
        ofReal_norm_eq_enorm] at he
      simpa only [mul_pow] using pow_le_pow_left' he 4
    _ = (ENNReal.ofReal B ^ (4 : ℕ)) *
        (∫⁻ p in K, ‖f (Function.invFun (alignment d s) p)‖ₑ ^ (4 : ℕ)
          ∂halfSpaceMeasure) := lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ ≤ (ENNReal.ofReal B ^ (4 : ℕ)) *
        (ENNReal.ofReal D * ∫⁻ q, ‖f q‖ₑ ^ (4 : ℕ) ∂halfSpaceMeasure) :=
      mul_le_mul_left' (hdb _) _
    _ = _ := by rw [mul_assoc]

/-- Actual local L4 membership of any continuous row of the inverse pullback. -/
theorem compact_row_memLp (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K)
    (a : Point → E →L[ℝ] G) (ha : Continuous a)
    (f : Point → E) (hf : MemLp f 4 halfSpaceMeasure) :
    MemLp (fun p => a p (f (Function.invFun (alignment d s) p))) 4
      (halfSpaceMeasure.restrict K) := by
  refine ⟨?_, ?_⟩
  · have he : Continuous (fun z : (E →L[ℝ] G) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (he.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk
      (hf.1.comp_quasiMeasurePreserving (inverse_alignment_nonsingular d s hg)))).restrict
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    obtain ⟨C,hC,hb⟩ := compact_row_integral_bound d s hg K hK a ha
    apply lt_of_le_of_lt (hb f)
    apply ENNReal.mul_lt_top hC.lt_top
    have ht := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (μ := halfSpaceMeasure) (f := f) (p := 4) (by norm_num) (by norm_num)).mp hf.2
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using ht


end KWA3CoordinateLocalL4
