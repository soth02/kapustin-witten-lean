import A3L2Multiplier
import Mathlib.MeasureTheory.Function.Holder

/-! A measurable uniformly bounded field of bilinear coefficients acts on
actual half-space L4 classes with values in L2. No inverse or scalar input. -/
noncomputable section
namespace KWA2L4Bilinear
open MeasureTheory Filter KWTargetPerturbation KWTargetEnergy
open scoped ENNReal
local instance : Fact ((1:ℝ≥0∞)≤4) := ⟨by norm_num⟩
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance holder442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (4:ℝ≥0∞)=2*2 by norm_num, ENNReal.mul_inv, ←add_mul,
    ENNReal.inv_two_add_inv_two, one_mul] <;> norm_num⟩

theorem pointwise_bound (A:E→L[ℝ]E→L[ℝ]F) (C:ℝ) (hA:‖A‖≤C) (x y:E) :
    ‖A x y‖ ≤ C*‖x‖*‖y‖ :=
  ((A x).le_opNorm y).trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x)))
    (norm_nonneg y))

theorem applied_measurable (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure)
    (X Y:Lp E 4 halfSpaceMeasure) :
    AEStronglyMeasurable (fun p=>A p (X p) (Y p)) halfSpaceMeasure :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.prodMk (Lp.aestronglyMeasurable X))).prodMk (Lp.aestronglyMeasurable Y))

theorem applied_memLp (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X Y:Lp E 4 halfSpaceMeasure) :
    MemLp (fun p=>A p (X p) (Y p)) 2 halfSpaceMeasure := by
  apply ((Lp.memLp Y).norm.mul' (Lp.memLp X).norm).of_le_mul
    (applied_measurable A hA X Y)
  filter_upwards [hbound] with p hp
  simpa only [Real.norm_eq_abs, abs_mul, abs_norm, mul_assoc] using
    pointwise_bound (A p) C hp (X p) (Y p)

def multiply (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X Y:Lp E 4 halfSpaceMeasure) : Lp F 2 halfSpaceMeasure :=
  (applied_memLp A hA C hbound X Y).toLp (fun p=>A p (X p) (Y p))

theorem multiply_represents (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X Y:Lp E 4 halfSpaceMeasure) :
    (fun p=>multiply A hA C hbound X Y p)=ᵐ[halfSpaceMeasure]
      (fun p=>A p (X p) (Y p)) := (applied_memLp A hA C hbound X Y).coeFn_toLp

theorem multiply_norm (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X Y:Lp E 4 halfSpaceMeasure) : ‖multiply A hA C hbound X Y‖≤C*‖X‖*‖Y‖ := by
  have hb:∀ᵐ p ∂halfSpaceMeasure, ‖A p (X p) (Y p)‖≤C*‖‖X p‖*‖Y p‖‖ := by
    filter_upwards [hbound] with p hp
    simpa only [Real.norm_eq_abs, abs_mul, abs_norm, mul_assoc] using
      pointwise_bound (A p) C hp (X p) (Y p)
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p:=2) hb
  have hp : eLpNorm (fun p=>‖X p‖*‖Y p‖) 2 halfSpaceMeasure ≤
      eLpNorm X 4 halfSpaceMeasure * eLpNorm Y 4 halfSpaceMeasure := by
    simpa only [eLpNorm_norm] using
      (eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2)
        (Lp.aestronglyMeasurable Y).norm (Lp.aestronglyMeasurable X).norm)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top X) (Lp.eLpNorm_ne_top Y)))
    (hh.trans (mul_le_mul_left' hp _))
  rw [multiply,Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,Lp.norm_def,mul_assoc] using ht

def multiplyLinear (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C) :
    Lp E 4 halfSpaceMeasure →ₗ[ℝ] Lp E 4 halfSpaceMeasure →ₗ[ℝ] Lp F 2 halfSpaceMeasure :=
  LinearMap.mk₂ ℝ (multiply A hA C hbound)
    (by
      intro X Y Z
      apply Lp.ext
      filter_upwards [multiply_represents A hA C hbound (X+Y) Z,
        multiply_represents A hA C hbound X Z,multiply_represents A hA C hbound Y Z,
        Lp.coeFn_add X Y,Lp.coeFn_add (multiply A hA C hbound X Z)
          (multiply A hA C hbound Y Z)] with p hxy hx hy hadd hout
      simp only [Pi.add_apply,Pi.smul_apply,hxy,hout,hadd,hx,hy,map_add,ContinuousLinearMap.add_apply])
    (by
      intro c X Y
      apply Lp.ext
      filter_upwards [multiply_represents A hA C hbound (c • X) Y,
        multiply_represents A hA C hbound X Y,Lp.coeFn_smul c X,
        Lp.coeFn_smul c (multiply A hA C hbound X Y)] with p hcx hx hc hout
      simp only [Pi.add_apply,Pi.smul_apply,hcx,hout,hc,hx,map_smul,ContinuousLinearMap.smul_apply])
    (by
      intro X Y Z
      apply Lp.ext
      filter_upwards [multiply_represents A hA C hbound X (Y+Z),
        multiply_represents A hA C hbound X Y,multiply_represents A hA C hbound X Z,
        Lp.coeFn_add Y Z,Lp.coeFn_add (multiply A hA C hbound X Y)
          (multiply A hA C hbound X Z)] with p hyz hy hz hadd hout
      simp only [Pi.add_apply,Pi.smul_apply,hyz,hout,hadd,hy,hz,map_add])
    (by
      intro c X Y
      apply Lp.ext
      filter_upwards [multiply_represents A hA C hbound X (c • Y),
        multiply_represents A hA C hbound X Y,Lp.coeFn_smul c Y,
        Lp.coeFn_smul c (multiply A hA C hbound X Y)] with p hcy hy hc hout
      simp only [Pi.add_apply,Pi.smul_apply,hcy,hout,hc,hy,map_smul])

def multiplier (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C) :
    Lp E 4 halfSpaceMeasure →L[ℝ] Lp E 4 halfSpaceMeasure →L[ℝ] Lp F 2 halfSpaceMeasure :=
  (multiplyLinear A hA C hbound).mkContinuous₂ C (multiply_norm A hA C hC hbound)

theorem multiplier_norm (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C) :
    ‖multiplier A hA C hC hbound‖≤C :=
  LinearMap.mkContinuous₂_norm_le _ hC _

theorem multiplier_represents (A:Point→E→L[ℝ]E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X Y:Lp E 4 halfSpaceMeasure) :
    (fun p=>multiplier A hA C hC hbound X Y p)=ᵐ[halfSpaceMeasure]
      (fun p=>A p (X p) (Y p)) := multiply_represents A hA C hbound X Y

end KWA2L4Bilinear
