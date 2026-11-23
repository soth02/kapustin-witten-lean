import CSliceCarrier
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! # A bounded pointwise coefficient multiplier on a general measure

The accepted `KWA3L2Multiplier` is hard-wired to `Point` and
`halfSpaceMeasure`.  The transverse operator lives on the three-dimensional
`spatialMeasure`, so the same construction is redone once, generically. -/

noncomputable section
namespace KWCSliceMultiplier

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem applied_memLp (A : α → E →L[ℝ] F)
    (hA : AEStronglyMeasurable A μ) (C : ℝ)
    (hbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) (X : Lp E 2 μ) :
    MemLp (fun z => A z (X z)) 2 μ := by
  apply (Lp.memLp X).of_le_mul
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.prodMk (Lp.aestronglyMeasurable X))
  · filter_upwards [hbound] with z hz
    exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

def multiply (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) (C : ℝ)
    (hbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) (X : Lp E 2 μ) : Lp F 2 μ :=
  (applied_memLp A hA C hbound X).toLp (fun z => A z (X z))

theorem multiply_represents (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) (C : ℝ)
    (hbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) (X : Lp E 2 μ) :
    (fun z => multiply A hA C hbound X z) =ᵐ[μ] (fun z => A z (X z)) :=
  (applied_memLp A hA C hbound X).coeFn_toLp

def multiplyLinear (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) (C : ℝ)
    (hbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun := multiply A hA C hbound
  map_add' X Y := by
    ext1
    filter_upwards [multiply_represents A hA C hbound (X + Y),
      multiply_represents A hA C hbound X, multiply_represents A hA C hbound Y,
      Lp.coeFn_add X Y, Lp.coeFn_add (multiply A hA C hbound X)
        (multiply A hA C hbound Y)] with z hxy hx hy hadd hout
    simp only [hxy, hout, hadd, hx, hy, Pi.add_apply, map_add]
  map_smul' c X := by
    dsimp
    ext1
    filter_upwards [multiply_represents A hA C hbound (c • X),
      multiply_represents A hA C hbound X, Lp.coeFn_smul c X,
      Lp.coeFn_smul c (multiply A hA C hbound X)] with z hcx hx hc hout
    simp only [hcx, hout, hc, hx, Pi.smul_apply, map_smul]

theorem multiply_norm (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) (X : Lp E 2 μ) : ‖multiply A hA C hbound X‖ ≤ C * ‖X‖ := by
  have hb : ∀ᵐ z ∂μ, ‖A z (X z)‖ ≤ C * ‖X z‖ := by
    filter_upwards [hbound] with z hz
    exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) hb
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top X)) hh
  rw [multiply, Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, Lp.norm_def] using ht

def multiplier (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (multiplyLinear A hA C hbound).mkContinuous C (multiply_norm A hA C hC hbound)

theorem multiplier_represents (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) (X : Lp E 2 μ) :
    (fun z => multiplier A hA C hC hbound X z) =ᵐ[μ] (fun z => A z (X z)) :=
  multiply_represents A hA C hbound X

end KWCSliceMultiplier

#print axioms KWCSliceMultiplier.multiplier_represents
