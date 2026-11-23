import RegularityImports
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Pointwise multiplication by a measurable bounded field of actual
continuous linear coefficients on the fixed half-space L2 measure. -/
noncomputable section
namespace KWA3L2Multiplier
open MeasureTheory Filter KWTargetPerturbation KWTargetEnergy
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem applied_memLp (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X:Lp E 2 halfSpaceMeasure) :
    MemLp (fun p=>A p (X p)) 2 halfSpaceMeasure := by
  apply (Lp.memLp X).of_le_mul
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.prodMk (Lp.aestronglyMeasurable X))
  · filter_upwards [hbound] with p hp
    exact ((A p).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

def multiply (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X:Lp E 2 halfSpaceMeasure) : Lp F 2 halfSpaceMeasure :=
  (applied_memLp A hA C hbound X).toLp (fun p=>A p (X p))

theorem multiply_represents (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X:Lp E 2 halfSpaceMeasure) :
    (fun p=>multiply A hA C hbound X p)=ᵐ[halfSpaceMeasure] (fun p=>A p (X p)) :=
  (applied_memLp A hA C hbound X).coeFn_toLp

def multiplyLinear (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C) :
    Lp E 2 halfSpaceMeasure →ₗ[ℝ] Lp F 2 halfSpaceMeasure where
  toFun := multiply A hA C hbound
  map_add' X Y := by
    ext1
    filter_upwards [multiply_represents A hA C hbound (X+Y),
      multiply_represents A hA C hbound X,multiply_represents A hA C hbound Y,
      Lp.coeFn_add X Y,Lp.coeFn_add (multiply A hA C hbound X)
        (multiply A hA C hbound Y)] with p hxy hx hy hadd hout
    simp only [hxy,hout,hadd,hx,hy,Pi.add_apply,map_add]
  map_smul' c X := by
    dsimp
    ext1
    filter_upwards [multiply_represents A hA C hbound (c • X),
      multiply_represents A hA C hbound X,Lp.coeFn_smul c X,
      Lp.coeFn_smul c (multiply A hA C hbound X)] with p hcx hx hc hout
    simp only [hcx,hout,hc,hx,Pi.smul_apply,map_smul]

theorem multiply_norm (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X:Lp E 2 halfSpaceMeasure) : ‖multiply A hA C hbound X‖≤C*‖X‖ := by
  have hb:∀ᵐ p ∂halfSpaceMeasure, ‖A p (X p)‖≤C*‖X p‖ := by
    filter_upwards [hbound] with p hp
    exact ((A p).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hh:=eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p:=2) hb
  have ht:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top X)) hh
  rw [multiply,Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,Lp.norm_def] using ht

def multiplier (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C) :
    Lp E 2 halfSpaceMeasure →L[ℝ] Lp F 2 halfSpaceMeasure :=
  (multiplyLinear A hA C hbound).mkContinuous C (multiply_norm A hA C hC hbound)

theorem multiplier_norm (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C) :
    ‖multiplier A hA C hC hbound‖≤C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem multiplier_represents (A:Point→E→L[ℝ]F)
    (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
    (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C)
    (X:Lp E 2 halfSpaceMeasure) :
    (fun p=>multiplier A hA C hC hbound X p)=ᵐ[halfSpaceMeasure] (fun p=>A p (X p)) :=
  multiply_represents A hA C hbound X

end KWA3L2Multiplier
