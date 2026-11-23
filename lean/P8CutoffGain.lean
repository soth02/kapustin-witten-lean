import P8GainFatou

noncomputable section
set_option autoImplicit false
namespace KWP8Gain
open KWP8Truncation MeasureTheory Filter Set
open scoped ENNReal Topology
variable {α : Type*} [MeasurableSpace α]

/-- The positive part of a cutoff gives a true L16 neighborhood of the same
field once the actual cutoff-truncation norms have a uniform bound. -/
theorem cutoff_truncation_L4_implies_L16 (mu : Measure α) (K N : Set α)
    (hN : MeasurableSet N) (hNK : N⊆K) (η : α→ℝ) (U : α→E)
    (hU : AEStronglyMeasurable U (mu.restrict K))
    (hη : ∀p∈N,(1/2:ℝ)≤η p) (C : ℝ≥0∞) (hC : C<⊤)
    (hb : ∀n : ℕ,eLpNorm (fun p=>η p*H ((n:ℝ)+1) (U p)) 4 mu≤C) :
    MemLp U 16 (mu.restrict N) := by
  apply uniform_truncation_L4_implies_L16 (mu.restrict N) U
    (hU.mono_measure (Measure.restrict_mono hNK le_rfl)) (2*C)
    (ENNReal.mul_lt_top (by norm_num) hC)
  intro n
  have he : eLpNorm (fun p=>H ((n:ℝ)+1) (U p)) 4 (mu.restrict N)≤
      2*eLpNorm (fun p=>η p*H ((n:ℝ)+1) (U p)) 4 (mu.restrict N) := by
    have hh : ∀ᵐp ∂mu.restrict N,‖H ((n:ℝ)+1) (U p)‖≤
        2*‖η p*H ((n:ℝ)+1) (U p)‖ := by
      filter_upwards [ae_restrict_mem hN] with p hp
      have hhalf := hη p hp
      have ha : 0≤η p := by linarith
      have hmul := mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*η p by linarith)
        (norm_nonneg (H ((n:ℝ)+1) (U p)))
      simpa only [one_mul,norm_mul,Real.norm_of_nonneg ha,mul_assoc] using hmul
    simpa only [ENNReal.ofReal_ofNat] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 4
  exact he.trans (mul_le_mul_left'
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb n)) 2)

end KWP8Gain
