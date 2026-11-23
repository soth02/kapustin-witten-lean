import BoundedCompositionL2

noncomputable section
namespace KWBoundedComposition
open KWTargetPerturbation MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bounded_apply_memLp {μ : Measure Point} (A : E → E →L[ℝ] F)
    (hA : Continuous A) (M : ℝ) (hM : ∀ z, ‖A z‖ ≤ M)
    {u v : Point → E} (hu : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ) :
    MemLp (fun p => A (u p) (v p)) 2 μ := by
  have hc : Continuous (fun z : E × E => A z.1 z.2) :=
    (hA.comp continuous_fst).clm_apply continuous_snd
  apply hv.of_le_mul (hc.comp_aestronglyMeasurable (hu.prodMk hv.1))
  exact Eventually.of_forall fun p => ((A (u p)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))

/-- Continuity and a uniform first-derivative bound suffice for the DCT
term. The multiplier is the fixed limiting weak derivative; no second
derivative or pointwise bound on approximating gradients is used. -/
theorem bounded_coefficient_square_error {μ : Measure Point}
    (A : E → E →L[ℝ] F) (hA : Continuous A) (M : ℝ)
    (hM : ∀ z, ‖A z‖ ≤ M) {u : ℕ → Point → E} {v w : Point → E}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hv : AEStronglyMeasurable v μ)
    (hw : MemLp w 2 μ)
    (ht : ∀ᵐ p ∂μ, Tendsto (fun n => u n p) atTop (𝓝 (v p))) :
    Tendsto (fun n => ∫⁻ p, ‖(A (u n p) - A (v p)) (w p)‖ₑ ^ (2 : ℕ) ∂μ)
      atTop (𝓝 0) := by
  have hc : Continuous (fun z : (E × E) × E => (A z.1.1 - A z.1.2) z.2) := by
    fun_prop
  have hmeas n : AEStronglyMeasurable
      (fun p => (A (u n p) - A (v p)) (w p)) μ :=
    hc.comp_aestronglyMeasurable (((hu n).prodMk hv).prodMk hw.1)
  have hb n p : ‖(A (u n p) - A (v p)) (w p)‖ ≤ (2 * M) * ‖w p‖ := by
    apply ((A (u n p) - A (v p)).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hM (u n p), hM (v p)])
  have hsq n p : ‖(A (u n p) - A (v p)) (w p)‖ₑ ^ (2 : ℕ) ≤
      ENNReal.ofReal (2 * M) ^ (2 : ℕ) * ‖w p‖ₑ ^ (2 : ℕ) := by
    have he := ENNReal.ofReal_le_ofReal (hb n p)
    rw [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm_eq_enorm,
      ofReal_norm_eq_enorm] at he
    simpa only [mul_pow] using pow_le_pow_left' he 2
  have hwfin : (∫⁻ p, ‖w p‖ₑ ^ (2 : ℕ) ∂μ) < ⊤ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (μ := μ) (f := w) (p := 2) (by norm_num) (by norm_num)).mp hw.2
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
  have hfin : (∫⁻ p, ENNReal.ofReal (2 * M) ^ (2 : ℕ) * ‖w p‖ₑ ^ (2 : ℕ) ∂μ) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hwfin.ne
  have hlim : ∀ᵐ p ∂μ, Tendsto
      (fun n => ‖(A (u n p) - A (v p)) (w p)‖ₑ ^ (2 : ℕ)) atTop (𝓝 0) := by
    filter_upwards [ht] with p hp
    have hcont : Continuous (fun z : E => ‖(A z - A (v p)) (w p)‖ₑ ^ (2 : ℕ)) := by
      fun_prop
    simpa using hcont.continuousAt.tendsto.comp hp
  have hh := tendsto_lintegral_of_dominated_convergence'
    (fun p => ENNReal.ofReal (2 * M) ^ (2 : ℕ) * ‖w p‖ₑ ^ (2 : ℕ))
    (fun n => (hmeas n).enorm.pow_const 2)
    (fun n => Eventually.of_forall (hsq n)) hfin hlim
  simpa using hh

theorem bounded_derivative_strongL2 {μ : Measure Point}
    (A : E → E →L[ℝ] F) (hA : Continuous A) (M : ℝ)
    (hM : ∀ z, ‖A z‖ ≤ M) {u w : ℕ → Point → E} {v z : Point → E}
    (hu : StrongL2 μ u v) (hw : StrongL2 μ w z)
    (hae : ∀ᵐ p ∂μ, Tendsto (fun n => u n p) atTop (𝓝 (v p))) :
    StrongL2 μ (fun n p => A (u n p) (w n p)) (fun p => A (v p) (z p)) := by
  refine ⟨fun n => bounded_apply_memLp A hA M hM (hu.sequence_memLp n).1
      (hw.sequence_memLp n),
    bounded_apply_memLp A hA M hM hu.limit_memLp.1 hw.limit_memLp, ?_⟩
  have hc : Continuous (fun q : (E × E) × E => (A q.1.1 - A q.1.2) q.2) := by
    fun_prop
  have hmeas n : AEStronglyMeasurable
      (fun p => (A (u n p) - A (v p)) (z p)) μ :=
    hc.comp_aestronglyMeasurable
      (((hu.sequence_memLp n).1.prodMk hu.limit_memLp.1).prodMk hw.limit_memLp.1)
  have hcint := bounded_coefficient_square_error A hA M hM
    (fun n => (hu.sequence_memLp n).1) hu.limit_memLp.1 hw.limit_memLp hae
  have hce n : eLpNorm (fun p => (A (u n p) - A (v p)) (z p)) 2 μ =
      (∫⁻ p, ‖(A (u n p) - A (v p)) (z p)‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num
  have hct : Tendsto
      (fun n => eLpNorm (fun p => (A (u n p) - A (v p)) (z p)) 2 μ) atTop (𝓝 0) := by
    simp_rw [hce]
    have hh := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp hcint
    simpa using hh
  have hbt n : eLpNorm (fun p => A (u n p) (w n p - z p)) 2 μ ≤
      ENNReal.ofReal M * eLpNorm (fun p => w n p - z p) 2 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    exact Eventually.of_forall fun p => ((A (u n p)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hbtend := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
    hw.error_tendsto (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hbtend
  have hsum := hbtend.add hct
  simp only [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le _)
  intro n
  have he : (fun p => A (u n p) (w n p) - A (v p) (z p)) =
      (fun p => A (u n p) (w n p - z p)) +
        (fun p => (A (u n p) - A (v p)) (z p)) := by
    ext p
    simp only [Pi.add_apply, map_sub, ContinuousLinearMap.sub_apply]
    abel
  dsimp only
  rw [he]
  exact (eLpNorm_add_le
    (bounded_apply_memLp A hA M hM (hu.sequence_memLp n).1
      ((hw.sequence_memLp n).sub hw.limit_memLp)).1 (hmeas n) (by norm_num)).trans
        (add_le_add_right (hbt n) _)

end KWBoundedComposition
