import A2WeightedCore
import A2QuadraticAlgebra
import Mathlib.MeasureTheory.Function.Holder

/-! Actual compact-core weighted quadratic KW estimate. The affine gauge row
is zero. The output norm below is the Euclidean 24-coefficient integral,
and the input energies differentiate the actual weighted fields. -/
noncomputable section
set_option maxHeartbeats 800000
namespace KWQuadraticEnergy
open KWTargetPerturbation KWTargetEnergy KWA2CoreSobolev KWA2WeightedCore
open KWA2QuadraticAlgebra KWAlignedAugmentedSource KWWeightedAugmentedSource
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

def quadraticOutput (v:Correction) : Output := fun p=>quadratic (correctionValue v p)
def sourceNorm (f:Output) : ℝ≥0∞ :=
  (∫⁻p,ENNReal.ofReal (KWAlignedAugmentedSource.density (f p)) ∂halfSpaceMeasure)^(1/2:ℝ)

private theorem holder_bilinear (f g:Point→State)
    (hf:AEStronglyMeasurable f halfSpaceMeasure)
    (hg:AEStronglyMeasurable g halfSpaceMeasure) :
    eLpNorm (fun p=>bilinear (f p) (g p)) 2 halfSpaceMeasure ≤
      (‖bilinear‖₊:ℝ≥0∞)*eLpNorm f 4 halfSpaceMeasure*eLpNorm g 4 halfSpaceMeasure := by
  letI:ENNReal.HolderTriple 4 4 2:=⟨by
    rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_inv,←add_mul,
      ENNReal.inv_two_add_inv_two,one_mul] <;> norm_num⟩
  exact eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p:=4) (q:=4) (r:=2)
    hf hg (fun x y=>bilinear x y) ‖bilinear‖₊
    (Filter.Eventually.of_forall (fun p=>bilinear_bound (f p) (g p)))

theorem weighted_difference_PiL2 (epsilon:ℝ) (u v:Correction) (hu:Core u) (hv:Core v) :
    eLpNorm (weightedOutput epsilon (quadraticOutput u-quadraticOutput v)) 2 halfSpaceMeasure ≤
      ((‖bilinear‖₊*sobolevConstant*sobolevConstant:ℝ≥0):ℝ≥0∞)*
        (weightedEnergy epsilon u+weightedEnergy epsilon v)*energy (u-v) := by
  let f:=correctionValue (weightedCorrection epsilon u)
  let g:=correctionValue (weightedCorrection epsilon v)
  let h:=correctionValue (u-v)
  have hf:Continuous f:=(core_weighted epsilon u hu).1.continuous
  have hg:Continuous g:=(core_weighted epsilon v hv).1.continuous
  have hh:Continuous h:=(core_sub u v hu hv).1.continuous
  have he:weightedOutput epsilon (quadraticOutput u-quadraticOutput v)=
      fun p=>bilinear ((f+g) p) (h p) := by
    funext p
    simp only [weightedOutput,Pi.sub_apply,quadraticOutput,weighted_difference]
    change bilinear ((weight epsilon (p 3))⁻¹ • (correctionValue u p+correctionValue v p))
      (correctionValue u p-correctionValue v p)=_
    rw [smul_add]
    rfl
  rw [he]
  calc
    _≤(‖bilinear‖₊:ℝ≥0∞)*eLpNorm (f+g) 4 halfSpaceMeasure*
        eLpNorm h 4 halfSpaceMeasure :=
      holder_bilinear (f+g) h (hf.add hg).aestronglyMeasurable hh.aestronglyMeasurable
    _≤(‖bilinear‖₊:ℝ≥0∞)*(eLpNorm f 4 halfSpaceMeasure+eLpNorm g 4 halfSpaceMeasure)*
        eLpNorm h 4 halfSpaceMeasure := by
      gcongr
      exact eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num)
    _≤(‖bilinear‖₊:ℝ≥0∞)*(sobolevConstant*weightedEnergy epsilon u+
        sobolevConstant*weightedEnergy epsilon v)*(sobolevConstant*energy (u-v)) := by
      gcongr
      · exact core_sobolev _ (core_weighted epsilon u hu)
      · exact core_sobolev _ (core_weighted epsilon v hv)
      · exact core_sobolev _ (core_sub u v hu hv)
    _=_ := by simp only [ENNReal.coe_mul]; ring

private theorem output_density_nonneg (E:Value) : 0≤KWAlignedAugmentedSource.density E := by
  unfold KWAlignedAugmentedSource.density
  positivity

private theorem output_sqrt_bound (E:Value) :
    Real.sqrt (KWAlignedAugmentedSource.density E)≤5*‖E‖ := by
  have hd:KWAlignedAugmentedSource.density E≤24*‖E‖^2 := by
    calc
      _≤∑r:Fin 8,∑k:Fin 3,‖E‖^2 := by
        apply Finset.sum_le_sum; intro r hr
        apply Finset.sum_le_sum; intro k hk
        have h:|E r k|≤‖E‖:= (norm_le_pi_norm (E r) k).trans (norm_le_pi_norm E r)
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg E)).mpr h
      _=24*‖E‖^2 := by simp; ring
  have hs:=Real.sq_sqrt (output_density_nonneg E)
  have hn:=Real.sqrt_nonneg (KWAlignedAugmentedSource.density E)
  have he:=norm_nonneg E
  nlinarith [sq_nonneg ‖E‖]

theorem sourceNorm_le_PiL2 (f:Output) : sourceNorm f≤5*eLpNorm f 2 halfSpaceMeasure := by
  have he:eLpNorm (fun p=>Real.sqrt (KWAlignedAugmentedSource.density (f p))) 2
      halfSpaceMeasure=sourceNorm f := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num [sourceNorm]
    congr 1
    apply lintegral_congr
    intro p
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      ←ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
      Real.sq_sqrt (output_density_nonneg _)]
  rw [←he]
  have hb:∀p,‖Real.sqrt (KWAlignedAugmentedSource.density (f p))‖≤5*‖f p‖:=by
    intro p
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using output_sqrt_bound (f p)
  simpa only [ENNReal.ofReal_ofNat] using
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ:=halfSpaceMeasure) (p:=2)
      (Filter.Eventually.of_forall hb)

def quadraticConstant : ℝ≥0 := 5*‖bilinear‖₊*sobolevConstant*sobolevConstant

/-- The actual weighted quadratic difference estimate, for arbitrary real
weight exponent on compact interior fields. All constants precede the fields. -/
theorem weighted_quadratic_energy (epsilon:ℝ) (u v:Correction) (hu:Core u) (hv:Core v) :
    sourceNorm (weightedOutput epsilon (quadraticOutput u-quadraticOutput v)) ≤
      quadraticConstant*(weightedEnergy epsilon u+weightedEnergy epsilon v)*energy (u-v) := by
  calc
    _≤5*eLpNorm (weightedOutput epsilon (quadraticOutput u-quadraticOutput v)) 2 halfSpaceMeasure :=
      sourceNorm_le_PiL2 _
    _≤5*(((‖bilinear‖₊*sobolevConstant*sobolevConstant:ℝ≥0):ℝ≥0∞)*
        (weightedEnergy epsilon u+weightedEnergy epsilon v)*energy (u-v)) := by
      gcongr
      exact weighted_difference_PiL2 epsilon u v hu hv
    _=_ := by simp only [quadraticConstant,ENNReal.coe_mul,ENNReal.coe_ofNat]; ring

end KWQuadraticEnergy
