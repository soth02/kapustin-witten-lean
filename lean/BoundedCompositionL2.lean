import A3EuclideanCoordinates
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
namespace KWBoundedComposition
open KWTargetPerturbation MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {F : Type*} [NormedAddCommGroup F]

/-- Strong L2 convergence of the actual representatives, including membership. -/
structure StrongL2 (μ : Measure Point) (u : ℕ → Point → F) (v : Point → F) : Prop where
  sequence_memLp : ∀ n, MemLp (u n) 2 μ
  limit_memLp : MemLp v 2 μ
  error_tendsto : Tendsto (fun n => eLpNorm (fun p => u n p - v p) 2 μ)
    atTop (𝓝 0)

theorem StrongL2.of_toLp {μ : Measure Point} {u : ℕ → Point → F} {v : Point → F}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (ht : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v))) :
    StrongL2 μ u v := by
  refine ⟨hu, hv, ?_⟩
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ v hv).mp ht
  convert h using 1
  ext n
  exact eLpNorm_congr_ae ((hu n).coeFn_toLp.mono (fun p hp => by simp [hp]))

theorem StrongL2.subsequence {μ : Measure Point} {u : ℕ → Point → F} {v : Point → F}
    (h : StrongL2 μ u v) (ns : ℕ → ℕ) (hns : StrictMono ns) :
    StrongL2 μ (fun n => u (ns n)) v :=
  ⟨fun n => h.sequence_memLp (ns n), h.limit_memLp,
    h.error_tendsto.comp hns.tendsto_atTop⟩

theorem StrongL2.exists_subsequence_ae {μ : Measure Point} {u : ℕ → Point → F}
    {v : Point → F} (h : StrongL2 μ u v) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ p ∂μ, Tendsto (fun n => u (ns n) p) atTop (𝓝 (v p)) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (h.sequence_memLp n).1) h.limit_memLp.1 h.error_tendsto

theorem StrongL2.of_square_error {μ : Measure Point} {u : ℕ → Point → F}
    {v : Point → F} (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (ht : Tendsto (fun n => ∫⁻ p, ‖u n p - v p‖ₑ ^ (2 : ℕ) ∂μ)
      atTop (𝓝 0)) : StrongL2 μ u v := by
  refine ⟨hu, hv, ?_⟩
  have he n : eLpNorm (fun p => u n p - v p) 2 μ =
      (∫⁻ p, ‖u n p - v p‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num
  simp_rw [he]
  have hh := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp ht
  simpa using hh

variable {E : Type*} [NormedAddCommGroup E]

theorem StrongL2.lipschitz_comp {μ : Measure Point} {u : ℕ → Point → E} {v : Point → E}
    (h : StrongL2 μ u v) {G : E → F} {M : ℝ≥0} (hG : LipschitzWith M G)
    (hG0 : G 0 = 0) : StrongL2 μ (fun n p => G (u n p)) (fun p => G (v p)) := by
  refine ⟨fun n => hG.comp_memLp hG0 (h.sequence_memLp n),
    hG.comp_memLp hG0 h.limit_memLp, ?_⟩
  have hb n : eLpNorm (fun p => G (u n p) - G (v p)) 2 μ ≤
      ENNReal.ofReal (M : ℝ) * eLpNorm (fun p => u n p - v p) 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (Eventually.of_forall (fun p => hG.norm_sub_le _ _)) 2
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M : ℝ))
    h.error_tendsto (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le _) hb

end KWBoundedComposition
