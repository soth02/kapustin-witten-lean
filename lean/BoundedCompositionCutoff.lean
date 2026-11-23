import BoundedCompositionAlgebra

noncomputable section
namespace KWBoundedComposition
open KWTargetPerturbation MeasureTheory Filter Set
open scoped ENNReal Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem StrongL2.bounded_smul {μ : Measure Point} {u : ℕ → Point → F} {v : Point → F}
    (h : StrongL2 μ u v) (q : Point → ℝ) (hq : AEStronglyMeasurable q μ)
    (M : ℝ) (hb : ∀ᵐ p ∂μ, ‖q p‖ ≤ M) :
    StrongL2 μ (fun n p => q p • u n p) (fun p => q p • v p) := by
  have hm {f : Point → F} (hf : MemLp f 2 μ) :
      MemLp (fun p => q p • f p) 2 μ := by
    apply hf.of_le_mul (hq.smul hf.1)
    filter_upwards [hb] with p hp
    simpa only [norm_smul] using mul_le_mul_of_nonneg_right hp (norm_nonneg (f p))
  refine ⟨fun n => hm (h.sequence_memLp n), hm h.limit_memLp, ?_⟩
  have he n : eLpNorm (fun p => q p • u n p - q p • v p) 2 μ ≤
      ENNReal.ofReal M * eLpNorm (fun p => u n p - v p) 2 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    filter_upwards [hb] with p hp
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
    h.error_tendsto (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le _) he

theorem StrongL2.compact_smul {μ : Measure Point} (K : Set Point) (hK : IsCompact K)
    {u : ℕ → Point → F} {v : Point → F} (h : StrongL2 (μ.restrict K) u v)
    (q : Point → ℝ) (hq : Continuous q) :
    StrongL2 (μ.restrict K) (fun n p => q p • u n p) (fun p => q p • v p) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hq.continuousOn
  apply h.bounded_smul q hq.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact hM p hp

end KWBoundedComposition
