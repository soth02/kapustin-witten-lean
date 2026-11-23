import Input1ConeHReg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open MeasureTheory Filter Set
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input1RegularityFourier

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
def Test (χ : SpatialPoint→ℝ) : Prop := ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ spatialH
def Local {m : ℕ} (f : SpatialPoint→E m) : Prop := ∀ K : Set SpatialPoint, IsCompact K → K⊆spatialH →
  MemLp f 2 (spatialMeasure.restrict K)
noncomputable def wave (ξ : SpatialPoint) (θ : ℝ) (z : SpatialPoint) : ℝ := Real.cos ((∑ j : Fin 3, ξ j*z j)+θ)
noncomputable def moment {m : ℕ} (f : SpatialPoint→E m) (χ : SpatialPoint→ℝ) (ξ : SpatialPoint) (θ : ℝ) : E m :=
  ∫ z, (χ z*wave ξ θ z) • f z ∂spatialMeasure

theorem wave_smooth (ξ : SpatialPoint) (θ : ℝ) : ContDiff ℝ ∞ (wave ξ θ) := by
  apply Real.contDiff_cos.comp
  exact (ContDiff.sum (fun j _ => contDiff_const.mul ((ContinuousLinearMap.proj j : SpatialPoint→L[ℝ]ℝ).contDiff))).add contDiff_const

theorem Test.mul_local {χ g : SpatialPoint→ℝ} (hc : Test χ) (hg : ContDiffOn ℝ ∞ g spatialH) :
    Test (fun z => χ z*g z) := by
  have ht := tsupport_mul_subset_left (f:=χ) (g:=g)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_),hc.2.1.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hc.2.2⟩
  by_cases h : z∈tsupport χ
  · have ho : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply (2:Fin 3))
    exact hc.1.contDiffAt.mul ((hg z (hc.2.2 h)).contDiffAt (ho.mem_nhds (hc.2.2 h)))
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with y hy
    change χ y=0 at hy
    simp [hy]

noncomputable def dc (χ : SpatialPoint→ℝ) (j : Fin 3) (z : SpatialPoint) := fderiv ℝ χ z (Pi.single j 1)
theorem dc_eq {χ : SpatialPoint→ℝ} (hc : ContDiff ℝ ∞ χ) (j : Fin 3) (z : SpatialPoint) :
    spatialCoordDeriv χ z j=dc χ j z := by
  exact ((hc.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq (z j)
    (hasDerivAt_update z j (z j)) (by simp)).deriv

theorem Test.derivative {χ : SpatialPoint→ℝ} (hc : Test χ) (j : Fin 3) : Test (dc χ j) := by
  have ht : tsupport (dc χ j)⊆tsupport χ := by
    apply (closure_mono (show Function.support (dc χ j)⊆Function.support (fderiv ℝ χ) from ?_)).trans (tsupport_fderiv_subset ℝ)
    intro z hz hn
    exact hz (by simp [Input1RegularityFourier.dc,hn])
  exact ⟨(hc.1.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const,
    hc.2.1.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hc.2.2⟩

theorem local_integrable {m : ℕ} {f : SpatialPoint→E m} (hf : Local f) {χ : SpatialPoint→ℝ} (hc : Test χ) :
    Integrable (fun z => χ z • f z) spatialMeasure := by
  let K := tsupport χ
  have hK : IsCompact K := hc.2.1
  haveI : IsFiniteMeasure (spatialMeasure.restrict K) := ⟨by rw [Measure.restrict_apply_univ];exact (Measure.restrict_le_self (μ:=volume) (s:=spatialH) K).trans_lt hK.measure_lt_top⟩
  have hi := (hf K hK hc.2.2).integrable (by norm_num)
  obtain ⟨B,hB⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  apply (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans (tsupport_smul_subset_left χ f))).mp
  exact (hi.norm.const_mul B).mono' (hc.1.continuous.aestronglyMeasurable.smul hi.1) (ae_of_all _ (fun z => by
    rw [norm_smul];exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)))

theorem moment_integrable {m : ℕ} {f : SpatialPoint→E m} (hf : Local f) {χ : SpatialPoint→ℝ}
    (hc : Test χ) (ξ : SpatialPoint) (θ : ℝ) :
    Integrable (fun z => (χ z*wave ξ θ z) • f z) spatialMeasure :=
  local_integrable hf (hc.mul_local (wave_smooth ξ θ).contDiffOn)

theorem moment_bounded {m : ℕ} {f : SpatialPoint→E m} (hf : Local f) {χ : SpatialPoint→ℝ} (hc : Test χ) :
    ∃ C : ℝ, 0≤C ∧ ∀ ξ θ, ‖moment f χ ξ θ‖≤C := by
  refine ⟨∫ z, ‖χ z • f z‖ ∂spatialMeasure,integral_nonneg (fun _ => norm_nonneg _),?_⟩
  intro ξ θ
  refine (norm_integral_le_integral_norm _).trans (integral_mono (moment_integrable hf hc ξ θ).norm (local_integrable hf hc).norm (fun z => ?_))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_mul]
  have h : |wave ξ θ z|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) h) (norm_nonneg _)

end Input1RegularityFourier
