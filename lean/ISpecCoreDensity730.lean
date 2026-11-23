import ISpecCoreIBP730
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option autoImplicit false
noncomputable section
namespace KWISpecCoreDensity730
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecJetClosable730
open Set MeasureTheory Filter Function
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace

theorem scalarTest_isCore (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ {q : Space | 0 < q 2}) (v : V) :
    IsCore (fun p : Sphere => φ p.val • v) := by
  refine ⟨⟨fun q => φ q • v, hφ.smul contDiff_const, fun _ => rfl⟩,
    HasCompactSupport.of_compactSpace _, ?_⟩
  have ht : tsupport (fun p : Sphere => φ p.val • v) ⊆
      Subtype.val ⁻¹' tsupport φ := by
    apply closure_minimal ?_ ((isClosed_tsupport φ).preimage continuous_subtype_val)
    intro p hp
    apply subset_tsupport
    intro hz
    exact hp (by change φ p.val • v = 0; rw [hz, zero_smul])
  exact fun p hp => hs (ht hp)

noncomputable def scalarTest (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ {q : Space | 0 < q 2}) (k : Fin 8 × Fin 3) : Core :=
  ⟨fun p => φ p.val • EuclideanSpace.single k 1,
    scalarTest_isCore φ hφ hs (EuclideanSpace.single k 1)⟩

theorem coreL2_ae (xi : Core) : (fun p : Sphere => coreL2 xi p) =ᵐ[area] xi.val :=
  ((core_continuous xi).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace xi.val)).coeFn_toLp

theorem annihilates_scalarTest (g : AngularL2)
    (hg : ∀ eta : Core, ⟪g, coreL2 eta⟫_ℝ = 0)
    (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ {q : Space | 0 < q 2}) (k : Fin 8 × Fin 3) :
    (∫ p : Sphere, φ p.val * (g p) k ∂area) = 0 := by
  have h := hg (scalarTest φ hφ hs k)
  rw [L2.inner_def] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [coreL2_ae (scalarTest φ hφ hs k)] with p hp
  rw [hp]
  simp only [scalarTest, inner_smul_right, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul]

/-- Smooth compact ambient tests detect the fixed upper round-area L2 classes.
The ambient Borel measure is the pushforward of area, not Lebesgue measure. -/
theorem coreTestsSeparate : CoreTestsSeparate := by
  intro g hg
  have hj : MeasurableEmbedding (Subtype.val : Sphere → Space) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  let μ : Measure Space := Measure.map (Subtype.val : Sphere → Space) area
  have hgi : Integrable (fun p : Sphere => g p) area :=
    (Lp.memLp g).integrable (by norm_num)
  have hk (k : Fin 8 × Fin 3) : ∀ᵐ p : Sphere ∂area, (g p) k = 0 := by
    let f : Space → ℝ := Subtype.val.extend (fun p : Sphere => (g p) k) 0
    have hfcomp (p : Sphere) : f p.val = (g p) k :=
      Subtype.val_injective.extend_apply _ _ p
    have hfi : Integrable f μ := by
      apply hj.integrable_map_iff.mpr
      have hc := (EuclideanSpace.proj k : V →L[ℝ] ℝ).integrable_comp hgi
      simpa only [Function.comp_def, hfcomp] using hc
    have hU : IsOpen {q : Space | 0 < q 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    have hz : ∀ᵐ q ∂μ, q ∈ {q : Space | 0 < q 2} → f q = 0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hfi.locallyIntegrable.locallyIntegrableOn _)
      intro φ hφ _ hs
      change (∫ q : Space, φ q * f q ∂Measure.map Subtype.val area) = 0
      rw [hj.integral_map]
      simpa only [hfcomp] using annihilates_scalarTest g hg φ hφ hs k
    have hz' := (Measure.tendsto_ae_map hj.measurable.aemeasurable).eventually hz
    filter_upwards [hz', ae_restrict_mem upper_open.measurableSet] with p hp hpu
    exact (hfcomp p) ▸ hp hpu
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hk, Lp.coeFn_zero V 2 area] with p hp hzero
  rw [hzero]
  apply PiLp.ext
  intro k
  simpa using hp k

end KWISpecCoreDensity730
