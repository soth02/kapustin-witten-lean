import Completion754
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology RealInnerProductSpace
namespace KerRealStep5A5Completion754

noncomputable def intervalWeight (k : Fin 2) (y s : ℝ) : ℝ :=
  (Ioc 0 y).indicator (fun s => s ^ k.val) s

theorem intervalWeight_mem (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) :
    MemLp (intervalWeight k y) 2 rayMeasure := by
  have hc : HasCompactSupport (intervalWeight k y) := by
    apply HasCompactSupport.intro isCompact_Icc
    intro s hs
    exact indicator_of_not_mem (fun h => hs ⟨h.1.le, h.2⟩) _
  have hm : AEStronglyMeasurable (intervalWeight k y) rayMeasure :=
    ((measurable_id.pow_const k.val).aestronglyMeasurable.indicator measurableSet_Ioc)
  apply hc.memLp_of_bound hm (max 1 y)
  apply Eventually.of_forall
  intro s
  by_cases hs : s ∈ Ioc 0 y
  · fin_cases k
    · simp [intervalWeight, hs]
    · simp only [intervalWeight, indicator_of_mem hs, Fin.val_one, pow_one,
        Real.norm_eq_abs, abs_of_pos hs.1]
      exact hs.2.trans (le_max_right _ _)
  · simp only [intervalWeight, indicator_of_not_mem hs, norm_zero]
    exact (zero_le_one.trans (le_max_left _ _))

theorem weight_integral {n : ℕ} (k : Fin 2) {y : ℝ} (hy : 0 ≤ y)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    (∫ s, intervalWeight k y s • f s ∂rayMeasure) =
      ∫ s in (0 : ℝ)..y, (s ^ k.val) • f s := by
  have he : (fun s => intervalWeight k y s • f s) =
      (Ioc 0 y).indicator (fun s => (s ^ k.val) • f s) := by
    funext s
    by_cases hs : s ∈ Ioc 0 y <;> simp [intervalWeight, hs]
  rw [he, MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hy]
  congr 1
  rw [rayMeasure, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc 0 y ⊆ Ioi (0 : ℝ) from fun _ hx => hx.1)]

noncomputable def primitiveEval {n : ℕ} (k : Fin 2) (y : ℝ) (hy : 0 ≤ y) :
    RayL2 n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (y ^ (k.val + 1))⁻¹ •
    (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing rayMeasure 2 2
      ((intervalWeight_mem k hy).toLp (intervalWeight k y))

theorem primitiveEval_apply {n : ℕ} (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) (f : RayL2 n) :
    primitiveEval k y hy f = hardyKernel k f y := by
  simp only [primitiveEval, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  rw [hardyKernel, ← weight_integral k hy]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [(intervalWeight_mem k hy).coeFn_toLp] with s hs
  simp only [ContinuousLinearMap.lsmul_apply, hs]

/-- Local integrability at the zero anchor, without a continuity assumption. -/
theorem kernel_intervalIntegrable {n : ℕ} (k : Fin 2)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (hf : MemLp f 2 rayMeasure)
    {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun s => (s ^ k.val) • f s) volume 0 y := by
  have hm : MemLp (intervalWeight k y • f) 1 rayMeasure := hf.smul (intervalWeight_mem k hy)
  have hi : Integrable ((Ioc 0 y).indicator (fun s => (s ^ k.val) • f s)) rayMeasure := by
    convert memLp_one_iff_integrable.mp hm using 1
    funext s
    by_cases hs : s ∈ Ioc 0 y <;> simp [intervalWeight, hs]
  have hi' := (integrable_indicator_iff measurableSet_Ioc).mp hi
  have he : rayMeasure.restrict (Ioc 0 y) = volume.restrict (Ioc 0 y) := by
    rw [rayMeasure, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc 0 y ⊆ Ioi (0 : ℝ) from fun _ hx => hx.1)]
  rw [IntegrableOn, he] at hi'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).2 hi'

/-- The completion agrees almost everywhere with the literal normalized
primitive of its L2 representative. -/
theorem extension_identification {n : ℕ} (k : Fin 2) (f : RayL2 n) :
    (hardyExtension k f : ℝ → EuclideanSpace ℝ (Fin n)) =ᵐ[rayMeasure]
      hardyKernel k (f : ℝ → EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨v, hv, hvt⟩ := mem_closure_iff_seq_limit.mp (rayCore_dense n f)
  choose u hu using hv
  have hut : Tendsto (fun j => (u j : rayCore n).val) atTop (𝓝 f) := by
    have huv : (fun j => (u j : rayCore n).val) = v := funext fun j => hu j
    simpa only [huv] using hvt
  have hout : Tendsto (fun j => hardyExtension k (u j).val) atTop (𝓝 (hardyExtension k f)) :=
    (hardyExtension k).continuous.continuousAt.tendsto.comp hut
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hout).exists_seq_tendsto_ae
  have hce : ∀ j : ℕ,
      (hardyExtension k (u j).val : ℝ → EuclideanSpace ℝ (Fin n)) =ᵐ[rayMeasure]
        hardyKernel k ((u j).val : ℝ → EuclideanSpace ℝ (Fin n)) := by
    intro j
    rw [hardyExtension_core]
    exact ((coreOutput_mem k (u j)).coeFn_toLp).trans (kernel_congr k (coreRep_ae (u j)))
  filter_upwards [hsub, (ae_all_iff.mpr hce), ae_restrict_mem measurableSet_Ioi] with y hy he hypos
  have hp := (primitiveEval k y (show 0 < y from hypos).le).continuous.continuousAt.tendsto.comp hut
  have hp' : Tendsto (fun j => hardyKernel k ((u j).val : ℝ → EuclideanSpace ℝ (Fin n)) y)
      atTop (𝓝 (hardyKernel k (f : ℝ → EuclideanSpace ℝ (Fin n)) y)) := by
    simpa only [Function.comp_def, primitiveEval_apply] using hp
  have hpn := hp'.comp hns.tendsto_atTop
  have hsn : Tendsto (fun j => hardyKernel k ((u (ns j)).val : ℝ → EuclideanSpace ℝ (Fin n)) y)
      atTop (𝓝 ((hardyExtension k f : ℝ → EuclideanSpace ℝ (Fin n)) y)) := by
    simpa only [he] using hy
  exact tendsto_nhds_unique hsn hpn

/-- Arbitrary source estimates, now with the literal integral, for both
normalized half-line operators. Constants are 4 and 4/9 after squaring. -/
theorem halfline_hardy {n : ℕ} (k : Fin 2) (f : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : MemLp f 2 rayMeasure) :
    MemLp (hardyKernel k f) 2 rayMeasure ∧
    (∫ y, ‖hardyKernel k f y‖ ^ 2 ∂rayMeasure) ≤
      hardyConstant k ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂rayMeasure := by
  let u := hf.toLp f
  have he : (hardyExtension k u : ℝ → EuclideanSpace ℝ (Fin n)) =ᵐ[rayMeasure] hardyKernel k f :=
    (extension_identification k u).trans (kernel_congr k hf.coeFn_toLp)
  have hm : MemLp (hardyKernel k f) 2 rayMeasure := (Lp.memLp (hardyExtension k u)).ae_eq he
  refine ⟨hm, ?_⟩
  have hout : hm.toLp (hardyKernel k f) = hardyExtension k u := by
    apply Lp.ext
    exact hm.coeFn_toLp.trans he.symm
  rw [← toLp_sq _ hm, hout, ← toLp_sq _ hf]
  have hb := hardyExtension_bound k u
  have hc : 0 ≤ hardyConstant k := by fin_cases k <;> norm_num [hardyConstant]
  have hn := norm_nonneg (hardyExtension k u)
  have hp := mul_nonneg hc (norm_nonneg u)
  nlinarith [sq_nonneg (hardyConstant k * ‖u‖ - ‖hardyExtension k u‖)]

end KerRealStep5A5Completion754
