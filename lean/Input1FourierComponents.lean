import KerRealA1InteriorRegularityImport759
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory Set
open scoped ContDiff FourierTransform RealInnerProductSpace Topology
namespace Input1FourierMomentWeights

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Fiber (m : ℕ) := EuclideanSpace ℝ (Fin m)
def raw : Space ≃L[ℝ] SpatialPoint := EuclideanSpace.equiv (Fin 3) ℝ
def freq (w : Space) : SpatialPoint := (-2 * Real.pi) • raw w

def component {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (i : Fin m) (x : Space) : ℂ := ((χ (raw x) * f (raw x) i : ℝ) : ℂ)

def moment {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (ξ : SpatialPoint) (θ : ℝ) : Fiber m :=
  ∫ z, (χ z * Real.cos ((∑ j, ξ j * z j) + θ)) • f z ∂spatialMeasure

theorem localized_integrable {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (hL : ∀ K : Set SpatialPoint, IsCompact K → K ⊆ spatialH →
      MemLp f 2 (spatialMeasure.restrict K))
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ spatialH) :
    Integrable (fun z => χ z • f z) volume := by
  have hf := hL (tsupport χ) hc hs
  rw [spatialMeasure, Measure.restrict_restrict_of_subset hs] at hf
  letI : IsFiniteMeasure (volume.restrict (tsupport χ)) :=
    ⟨by simpa using hc.measure_lt_top (μ := volume)⟩
  have hi := (hf.integrable (by norm_num)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hχ hc
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro z hz
  by_contra! hn
  exact hz (by simp [image_eq_zero_of_nmem_tsupport hn])

private theorem raw_preserving : MeasurePreserving raw (volume : Measure Space) volume :=
  PiLp.volume_preserving_equiv (Fin 3)

theorem component_integrable {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (hi : Integrable (fun z => χ z • f z) volume) (i : Fin m) : Integrable (component f χ i) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hi
  have H : Integrable (fun z => ((χ z * f z i : ℝ) : ℂ)) volume := h.ofReal
  exact (raw_preserving.integrable_comp H.1).mpr H

private theorem trig_integrable {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (hi : Integrable (fun z => χ z • f z) volume) (ξ : SpatialPoint) (θ : ℝ) :
    Integrable (fun z => (χ z * Real.cos ((∑ j, ξ j * z j) + θ)) • f z) := by
  have hc : Continuous (fun z : SpatialPoint => Real.cos ((∑ j, ξ j * z j) + θ)) := by fun_prop
  have ha := hc.aestronglyMeasurable.smul hi.1
  have h := hi.norm.mono' ha (Filter.Eventually.of_forall (fun z => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)))
  simpa only [smul_smul, mul_comm] using h

private theorem phase (x w : Space) : (∑ j, freq w j * raw x j) = -2*Real.pi*⟪x,w⟫ := by
  simp only [freq, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change -2 * Real.pi * w j * x j = -2 * Real.pi * (w j * x j)
  ring

private theorem collapsed {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (hs : tsupport χ ⊆ spatialH) (hi : Integrable (fun z => χ z • f z) volume)
    (i : Fin m) (w : Space) (θ : ℝ) :
    (moment f χ (freq w) θ) i = ∫ x : Space,
      Real.cos ((-2 * Real.pi * ⟪x,w⟫) + θ) * (χ (raw x) * f (raw x) i) := by
  let F := fun z : SpatialPoint => (χ z * Real.cos ((∑ j, freq w j*z j)+θ)) • f z
  have H : Integrable F := trig_integrable f χ hi _ _
  have ht : (∫ z, F z ∂spatialMeasure) = ∫ z, F z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [F, image_eq_zero_of_nmem_tsupport (fun h => hz (hs h))]
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ z, F z ∂spatialMeasure) = _
  rw [ht, ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm H,
    ← raw_preserving.integral_comp raw.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  change (χ (raw x)*Real.cos ((∑ j, freq w j*raw x j)+θ))*f (raw x) i = _
  rw [phase]
  ring

theorem fourier_parts {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (hs : tsupport χ ⊆ spatialH) (hi : Integrable (fun z => χ z • f z) volume)
    (i : Fin m) (w : Space) :
    (𝓕 (component f χ i) w).re = (moment f χ (freq w) 0) i ∧
    (𝓕 (component f χ i) w).im = (moment f χ (freq w) (-(Real.pi / 2))) i := by
  let K := fun x : Space => Complex.exp ((↑(-2 * Real.pi * ⟪x,w⟫) : ℂ) * Complex.I) • component f χ i x
  have hK : Integrable K := by
    have hk := (Real.fourierIntegral_convergent_iff w).2 (component_integrable f χ hi i)
    simpa only [K, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using hk
  have eq : 𝓕 (component f χ i) w = ∫ x, K x := Real.fourierIntegral_eq' _ _
  rw [eq]
  change Complex.reCLM (∫ x, K x) = _ ∧ Complex.imCLM (∫ x, K x) = _
  rw [← Complex.reCLM.integral_comp_comm hK, ← Complex.imCLM.integral_comp_comm hK,
    collapsed f χ hs hi, collapsed f χ hs hi]
  constructor
  · apply integral_congr_ae
    filter_upwards with x
    change (Complex.exp ((↑(-2*Real.pi*⟪x,w⟫) : ℂ)*Complex.I) * ↑(χ (raw x)*f (raw x) i)).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re, add_zero]
  · apply integral_congr_ae
    filter_upwards with x
    change (Complex.exp ((↑(-2*Real.pi*⟪x,w⟫) : ℂ)*Complex.I) * ↑(χ (raw x)*f (raw x) i)).im = _
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im, Real.cos_add, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_neg, mul_one, sub_neg_eq_add]

end Input1FourierMomentWeights
#print axioms Input1FourierMomentWeights.fourier_parts
