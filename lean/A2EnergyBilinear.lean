import A2EnergyL4
import A2L4Bilinear
import A3OutputL2

/-! Genuine energy-to-output quadratic extension, before specializing the
measurable coefficient field to the aligned KW construction. -/
noncomputable section
namespace KWA2EnergyBilinear
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EnergyCarrier
open KWA2CoreSobolev KWA2CoreL4 KWA2EnergyL4 KWA3OutputL2 MeasureTheory Filter
open KWAlignedAugmentedSource
open scoped ENNReal

def outputPacking : Lp Value 2 halfSpaceMeasure →L[ℝ] OutputL2 :=
  KWA3L2Multiplier.multiplier (fun _ : Point=>packMap) aestronglyMeasurable_const
    5 (by norm_num) (Eventually.of_forall (fun _=>packMap_bound))

theorem outputPacking_bound : ‖outputPacking‖≤5 :=
  KWA3L2Multiplier.multiplier_norm _ _ _ (by norm_num) _

theorem outputPacking_represents (X:Lp Value 2 halfSpaceMeasure) :
    (fun p=>outputPacking X p)=ᵐ[halfSpaceMeasure] (fun p=>pack (X p)) :=
  KWA3L2Multiplier.multiplier_represents _ _ _ (by norm_num) _ X

variable (A:Point→State→L[ℝ]State→L[ℝ]Value)
  (hA:AEStronglyMeasurable A halfSpaceMeasure) (C:ℝ) (hC:0≤C)
  (hbound:∀ᵐ p ∂halfSpaceMeasure, ‖A p‖≤C) (nu:ℝ)

def energyLinear : EnergyCarrier nu →ₗ[ℝ] EnergyCarrier nu →ₗ[ℝ] OutputL2 :=
  LinearMap.mk₂ ℝ (fun X Y=>outputPacking
    (KWA2L4Bilinear.multiplier A hA C hC hbound (weightedValueMap nu X) (weightedValueMap nu Y)))
    (by intros; simp only [map_add,ContinuousLinearMap.add_apply])
    (by intros; simp only [map_smul,ContinuousLinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

theorem energyLinear_bound (X Y:EnergyCarrier nu) :
    ‖energyLinear A hA C hC hbound nu X Y‖≤
      (5*C*(sobolevConstant:ℝ)^2)*‖X‖*‖Y‖ := by
  have hX:= (weightedValueMap nu).le_opNorm X
  have hY:= (weightedValueMap nu).le_opNorm Y
  have hS:=weightedValueMap_norm nu
  have hM:=KWA2L4Bilinear.multiplier_norm A hA C hC hbound
  calc
    _≤5*‖KWA2L4Bilinear.multiplier A hA C hC hbound
        (weightedValueMap nu X) (weightedValueMap nu Y)‖ :=
      (outputPacking.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right outputPacking_bound (norm_nonneg _))
    _≤5*(C*‖weightedValueMap nu X‖*‖weightedValueMap nu Y‖) := by
      gcongr
      exact KWA2L4Bilinear.pointwise_bound _ C hM _ _
    _≤5*(C*((sobolevConstant:ℝ)*‖X‖)*((sobolevConstant:ℝ)*‖Y‖)) := by
      gcongr
      · exact hX.trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
      · exact hY.trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    _=_ := by ring

def energyBilinear : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2 :=
  (energyLinear A hA C hC hbound nu).mkContinuous₂
    (5*C*(sobolevConstant:ℝ)^2) (energyLinear_bound A hA C hC hbound nu)

theorem energyBilinear_norm : ‖energyBilinear A hA C hC hbound nu‖≤
    5*C*(sobolevConstant:ℝ)^2 :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

theorem energyBilinear_represents (u v:Correction) (hu:Core u) (hv:Core v) :
    (fun p=>energyBilinear A hA C hC hbound nu (coreElement nu u hu) (coreElement nu v hv) p)
      =ᵐ[halfSpaceMeasure] (fun p=>pack (A p (correctionValue (weightedCorrection nu u) p)
        (correctionValue (weightedCorrection nu v) p))) := by
  filter_upwards [outputPacking_represents
    (KWA2L4Bilinear.multiplier A hA C hC hbound
      (weightedValueMap nu (coreElement nu u hu)) (weightedValueMap nu (coreElement nu v hv))),
    KWA2L4Bilinear.multiplier_represents A hA C hC hbound
      (weightedValueMap nu (coreElement nu u hu)) (weightedValueMap nu (coreElement nu v hv)),
    weightedValueMap_represents nu u hu,weightedValueMap_represents nu v hv] with p ho hm hu' hv'
  change _ = _ at ho
  change outputPacking _ p = _
  rw [ho,hm,hu',hv']

end KWA2EnergyBilinear
