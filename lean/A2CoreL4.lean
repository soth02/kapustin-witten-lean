import A3EnergyCarrier
import A3StaticCoreLinear
import A3GraphInverse
noncomputable section
namespace KWA2CoreL4
open KWTargetPerturbation KWTargetEnergy KWStaticKWAlgebra KWA2CoreSobolev KWA2WeightedCore
open KWRegularityImports KWCoreEnergyFinite KWA3CoreLinear KWA3EnergyCarrier KWA3StaticCoreLinear
open MeasureTheory Set Filter
open scoped ENNReal Topology

instance four_ge_one : Fact ((1:ℝ≥0∞)≤4) := ⟨by norm_num⟩

abbrev State := Fields×Fields
abbrev StateL4 := Lp State 4 halfSpaceMeasure

theorem weighted_value_memLp (nu : ℝ) (u : Correction) (hu : Core u) :
    MemLp (correctionValue (weightedCorrection nu u)) 4 halfSpaceMeasure := by
  have hw := core_weighted nu u hu
  exact (hw.1.continuous.memLp_of_hasCompactSupport hw.2.1).mono_measure Measure.restrict_le_self

def coreValue (nu : ℝ) (u : Correction) (hu : Core u) : StateL4 :=
  (weighted_value_memLp nu u hu).toLp (correctionValue (weightedCorrection nu u))

theorem coreValue_represents (nu : ℝ) (u : Correction) (hu : Core u) :
    (fun p=>coreValue nu u hu p)=ᵐ[halfSpaceMeasure] correctionValue (weightedCorrection nu u) :=
  (weighted_value_memLp nu u hu).coeFn_toLp

private theorem weighted_value_add (nu : ℝ) (u v : Correction) :
    correctionValue (weightedCorrection nu (u+v))=
      correctionValue (weightedCorrection nu u)+correctionValue (weightedCorrection nu v) := by
  funext p
  apply Prod.ext <;> ext i k <;> simp [correctionValue,weightedCorrection,mul_add]
private theorem weighted_value_smul (nu c : ℝ) (u : Correction) :
    correctionValue (weightedCorrection nu (c • u))=
      c • correctionValue (weightedCorrection nu u) := by
  funext p
  apply Prod.ext <;> ext i k <;> simp [correctionValue,weightedCorrection,mul_left_comm]

theorem coreValue_add (nu : ℝ) (u v : Correction) (hu : Core u) (hv : Core v) :
    coreValue nu (u+v) (core_add u v hu hv)=coreValue nu u hu+coreValue nu v hv := by
  apply Lp.ext
  filter_upwards [coreValue_represents nu (u+v) (core_add u v hu hv),
    coreValue_represents nu u hu,coreValue_represents nu v hv,
    Lp.coeFn_add (coreValue nu u hu) (coreValue nu v hv)] with p hab ha hb he
  rw [hab,he,Pi.add_apply,ha,hb,weighted_value_add]
  rfl

theorem coreValue_smul (nu c : ℝ) (u : Correction) (hu : Core u) :
    coreValue nu (c • u) (core_smul c u hu)=c • coreValue nu u hu := by
  apply Lp.ext
  filter_upwards [coreValue_represents nu (c • u) (core_smul c u hu),
    coreValue_represents nu u hu,Lp.coeFn_smul c (coreValue nu u hu)] with p hab ha he
  rw [hab,he,Pi.smul_apply,ha,weighted_value_smul]
  rfl

theorem coreValue_zero (nu : ℝ) : coreValue nu 0 core_zero=0 := by
  simpa only [zero_smul] using coreValue_smul nu 0 0 core_zero

theorem coreValue_bound (nu : ℝ) (u : Correction) (hu : Core u) :
    ‖coreValue nu u hu‖≤(sobolevConstant:ℝ)*‖coreElement nu u hu‖ := by
  have h := core_sobolev (weightedCorrection nu u) (core_weighted nu u hu)
  change eLpNorm (correctionValue (weightedCorrection nu u)) 4 halfSpaceMeasure≤
    (sobolevConstant:ℝ≥0∞)*weightedEnergy nu u at h
  rw [←coreElement_energy nu u hu] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)) h
  rw [coreValue,Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,enorm_eq_nnnorm,ENNReal.coe_toReal,
    coe_nnnorm] using ht

end KWA2CoreL4
