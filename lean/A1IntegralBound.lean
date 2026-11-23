import A1Operator
import QuadraticEnergy
import CoreEnergyFinite

/-! Integral consumers for the actual aligned eight-row operator difference.
The coefficient expansion and pointwise bounds remain explicit hypotheses;
this file does not derive them from geometry or the scalar package. -/
noncomputable section
namespace KWA1IntegralBound
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWMinimumTarget
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1Operator
open KWRegularityImports KWCoreEnergyFinite KWQuadraticEnergy KWA2CoreSobolev
open MeasureTheory Set
open scoped ENNReal NNReal

def operatorDifference (d:Data) (s:Amplitude) (u:Correction) : Output :=
  alignedLinear d s u-staticLinear d u

private theorem output_density_nonneg (E:Value) : 0≤KWAlignedAugmentedSource.density E := by
  unfold KWAlignedAugmentedSource.density
  positivity

theorem sourceNorm_eq_L2 (f:Output) : sourceNorm f=
    eLpNorm (fun p=>Real.sqrt (KWAlignedAugmentedSource.density (f p))) 2 halfSpaceMeasure := by
  symm
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num [sourceNorm]
  congr 1
  apply lintegral_congr
  intro p
  rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ←ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
    Real.sq_sqrt (output_density_nonneg _)]

/-- Integrate an actual coefficient-density estimate on the physical H.
Neither smoothness nor measurability is silently used as a substitute for
the pointwise bound; monotonicity of the nonnegative integral suffices. -/
theorem sourceNorm_of_density_bound (f:Output) (u:Correction) (C:ℝ) (hC:0≤C)
    (hbound:∀p∈halfSpace, KWAlignedAugmentedSource.density (f p)≤
      C^2*KWTargetEnergy.density u p) :
    sourceNorm f≤ENNReal.ofReal C*energy u := by
  have hH:MeasurableSet halfSpace:=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hpoint:∀ᵐ p ∂halfSpaceMeasure,
      ‖Real.sqrt (KWAlignedAugmentedSource.density (f p))‖≤
        C*‖Real.sqrt (KWTargetEnergy.density u p)‖ := by
    filter_upwards [ae_restrict_mem hH] with p hp
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (output_density_nonneg _),mul_pow,
      Real.sq_sqrt (KWTargetEnergy.density_nonneg u p)]
    exact hbound p hp
  have h:=eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p:=2) hpoint
  simpa only [←sourceNorm_eq_L2,density_sqrt_L2] using h

/-- A uniform coefficient expansion, on actual120-slot jets, for every
compact-core field. This property is not supplied by ValidData or I0 here.
The nonzero exponent version is a separate conjugated expansion obligation. -/
def CoefficientExpansion (d:Data) (s:Amplitude) (nu:ℝ)
    (A:Point→(JetValue→L[ℝ]Value)) : Prop :=
  ∀u:Correction, Core u → ∀p∈halfSpace,
    weightedOutput nu (operatorDifference d s u) p=A p (energyJet nu u p)

private theorem output_density_le_norm (E:Value) :
    KWAlignedAugmentedSource.density E≤25*‖E‖^2 := by
  have h:KWAlignedAugmentedSource.density E≤24*‖E‖^2:=by
    calc
      _≤∑r:Fin 8,∑k:Fin 3,‖E‖^2 := by
        apply Finset.sum_le_sum; intro r hr
        apply Finset.sum_le_sum; intro k hk
        have hk:|E r k|≤‖E‖:=(norm_le_pi_norm (E r) k).trans (norm_le_pi_norm E r)
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg E)).mpr hk
      _=24*‖E‖^2 := by simp; ring
  nlinarith [sq_nonneg ‖E‖]

theorem actual_density_of_coefficients (d:Data) (s:Amplitude) (nu K:ℝ)
    (hK:0≤K) (A:Point→(JetValue→L[ℝ]Value))
    (hexp:CoefficientExpansion d s nu A)
    (hA:∀p∈halfSpace,‖A p‖≤K*amplitudeSize s)
    (u:Correction) (hu:Core u) (p:Point) (hp:p∈halfSpace) :
    KWAlignedAugmentedSource.density (weightedOutput nu (operatorDifference d s u) p)≤
      (5*K*amplitudeSize s)^2*KWTargetEnergy.density (weightedCorrection nu u) p := by
  rw [hexp u hu p hp]
  have hr:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  have hc:0≤K*amplitudeSize s:=mul_nonneg hK hr
  have hn:‖A p (energyJet nu u p)‖≤K*amplitudeSize s*‖energyJet nu u p‖ :=
    (A p).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _))
  have hs:‖A p (energyJet nu u p)‖^2≤
      (K*amplitudeSize s*‖energyJet nu u p‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr hn
  calc
    _≤25*‖A p (energyJet nu u p)‖^2:=output_density_le_norm _
    _≤25*(K*amplitudeSize s*‖energyJet nu u p‖)^2:=by gcongr
    _=(5*K*amplitudeSize s)^2*KWTargetEnergy.density (weightedCorrection nu u) p:=by
      rw [←energyJet_norm_sq]
      ring

/-- A actual coefficient-level hypothesis, rather than the requested L2
inequality, yields both the weighted integral estimate and finiteness. -/
theorem actual_weighted_operator_bound (d:Data) (s:Amplitude) (nu K:ℝ)
    (hK:0≤K) (A:Point→(JetValue→L[ℝ]Value))
    (hexp:CoefficientExpansion d s nu A)
    (hA:∀p∈halfSpace,‖A p‖≤K*amplitudeSize s)
    (u:Correction) (hu:Core u) :
    sourceNorm (weightedOutput nu (operatorDifference d s u))≤
      ENNReal.ofReal (5*K*amplitudeSize s)*weightedEnergy nu u ∧
    sourceNorm (weightedOutput nu (operatorDifference d s u))<⊤ := by
  have hr:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  have hh:=sourceNorm_of_density_bound
    (weightedOutput nu (operatorDifference d s u)) (weightedCorrection nu u)
    (5*K*amplitudeSize s) (by positivity)
    (actual_density_of_coefficients d s nu K hK A hexp hA u hu)
  refine ⟨hh,hh.trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weightedEnergy_finite nu u hu)

theorem actual_unweighted_operator_bound (d:Data) (s:Amplitude) (K:ℝ)
    (hK:0≤K) (A:Point→(JetValue→L[ℝ]Value))
    (hexp:CoefficientExpansion d s 0 A)
    (hA:∀p∈halfSpace,‖A p‖≤K*amplitudeSize s)
    (u:Correction) (hu:Core u) :
    sourceNorm (operatorDifference d s u)≤
      ENNReal.ofReal (5*K*amplitudeSize s)*energy u ∧
    sourceNorm (operatorDifference d s u)<⊤ := by
  have hw:weightedCorrection 0 u=u:=by
    ext p i k <;> simp [weightedCorrection,weight]
  have ho:weightedOutput 0 (operatorDifference d s u)=operatorDifference d s u:=by
    funext p
    simp [weightedOutput,weight]
  simpa only [ho,weightedEnergy,hw] using
    actual_weighted_operator_bound d s 0 K hK A hexp hA u hu

end KWA1IntegralBound
