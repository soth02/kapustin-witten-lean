import ISpecOmegaCoreBound726
import ISpecOmegaExt722
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
set_option autoImplicit false
noncomputable section
namespace KWKerRealISpecOmegaExtend726
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealDomain722
open KWKerRealISpecHilbert722 KWKerRealISpecOmegaExt722
open KWKerRealISpecOmegaCoreBound726
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

noncomputable def jetCore (x : jetRange) : Core := Classical.choose x.property

theorem jetCore_spec (x : jetRange) : KWKerRealISpec721.coreJet (jetCore x) = x.val :=
  Classical.choose_spec x.property

noncomputable def jetEmbedLinear : jetRange →ₗ[ℝ] HS where
  toFun x := coreEmbed (jetCore x)
  map_add' x y := by
    apply Subtype.ext
    change KWKerRealISpec721.coreJet (jetCore (x+y)) =
      KWKerRealISpec721.coreJet (jetCore x) + KWKerRealISpec721.coreJet (jetCore y)
    simp only [jetCore_spec]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    change KWKerRealISpec721.coreJet (jetCore (c • x)) =
      c • KWKerRealISpec721.coreJet (jetCore x)
    simp only [jetCore_spec]
    rfl

theorem jetEmbedLinear_norm (x : jetRange) : ‖jetEmbedLinear x‖ = ‖x‖ := by
  change ‖KWKerRealISpec721.coreJet (jetCore x)‖ = ‖x.val‖
  rw [jetCore_spec]

noncomputable def jetEmbed : jetRange →L[ℝ] HS :=
  jetEmbedLinear.mkContinuous 1 (fun x => by
    simpa only [one_mul] using (jetEmbedLinear_norm x).le)

theorem jetEmbed_core (xi : Core) :
    jetEmbed ⟨KWKerRealISpec721.coreJet xi, ⟨xi,rfl⟩⟩ = coreEmbed xi := by
  apply Subtype.ext
  exact jetCore_spec _

theorem jetEmbed_isometry : Isometry jetEmbed := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact jetEmbedLinear_norm (x-y)

theorem jetEmbed_dense : DenseRange jetEmbed := by
  intro z
  apply closure_mono (s := Set.range coreEmbed) _ (coreEmbed_dense z)
  rintro _ ⟨xi,rfl⟩
  exact ⟨⟨KWKerRealISpec721.coreJet xi,⟨xi,rfl⟩⟩, jetEmbed_core xi⟩

noncomputable def omegaJetsLinear : jetRange →ₗ[ℝ] LS where
  toFun x := omegaL2 (jetCore x)
  map_add' x y := by
    have he : jetCore (x+y) = addCore (jetCore x) (jetCore y) := by
      apply KWKerRealISpec721.coreJet_injective
      rw [coreJet_addCore, jetCore_spec, jetCore_spec, jetCore_spec]
      rfl
    rw [he, omegaL2_addCore]
  map_smul' c x := by
    have he : jetCore (c • x) = smulCore c (jetCore x) := by
      apply KWKerRealISpec721.coreJet_injective
      rw [coreJet_smulCore, jetCore_spec, jetCore_spec]
      rfl
    exact (congrArg omegaL2 he).trans (omegaL2_smulCore c (jetCore x))

theorem omegaJetsLinear_bound (h : IAngular) (x : jetRange) :
    ‖omegaJetsLinear x‖ ≤ Real.sqrt 276 * ‖x‖ := by
  have hb := omegaL2_core_bound h (jetCore x)
  have hn := KWKerRealISpec721.coreJet_norm_sq (jetCore x)
  rw [jetCore_spec] at hn
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 276)
  change ‖omegaL2 (jetCore x)‖ ≤ _
  have hx : ‖x.val‖ = ‖x‖ := rfl
  rw [hx] at hn
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, hs]
  nlinarith

noncomputable def omegaJets (h : IAngular) : jetRange →L[ℝ] LS :=
  omegaJetsLinear.mkContinuous (Real.sqrt 276) (omegaJetsLinear_bound h)

noncomputable def omegaExtension (h : IAngular) : HS →L[ℝ] LS :=
  (omegaJets h).extend jetEmbed jetEmbed_dense jetEmbed_isometry.isUniformInducing

theorem omegaExtension_core (h : IAngular) (xi : Core) :
    omegaExtension h (coreEmbed xi) = omegaL2 xi := by
  let x : jetRange := ⟨KWKerRealISpec721.coreJet xi,⟨xi,rfl⟩⟩
  have he : jetCore x = xi := KWKerRealISpec721.coreJet_injective (jetCore_spec x)
  rw [← jetEmbed_core xi]
  change (omegaJets h).extend jetEmbed jetEmbed_dense _ (jetEmbed x) = _
  rw [ContinuousLinearMap.extend_eq]
  change omegaL2 (jetCore x) = _
  rw [he]

theorem omegaExtension_limit (h : IAngular) (z : HS) :
    Tendsto (fun x : KWKerRealISpec721.CoreH => omegaL2 x.toCore)
      (coreApproach z) (𝓝 (omegaExtension h z)) := by
  have hc : Tendsto (fun x : KWKerRealISpec721.CoreH => coreEmbed x.toCore)
      (coreApproach z) (𝓝 z) := by
    exact tendsto_subtype_rng.mpr (coreApproach_jet_tendsto z)
  have ht := ((omegaExtension h).continuous.tendsto z).comp hc
  change Tendsto (fun x : KWKerRealISpec721.CoreH =>
    omegaExtension h (coreEmbed x.toCore)) (coreApproach z)
    (𝓝 (omegaExtension h z)) at ht
  simpa only [omegaExtension_core] using ht

theorem Omega2_eq_extension (h : IAngular) (z : HS) : Omega2 z = omegaExtension h z := by
  letI := coreApproach_neBot z
  exact (omegaExtension_limit h z).limUnder_eq

theorem omega2Limit (h : IAngular) : Omega2Limit := by
  intro z
  exact ⟨coreApproach_neBot z, (Omega2_eq_extension h z) ▸ omegaExtension_limit h z⟩

theorem omega2CoreAgreement (h : IAngular) : Omega2CoreAgreement := by
  intro xi
  rw [Omega2_eq_extension h, omegaExtension_core]

theorem omegaExtension_norm (h : IAngular) : ‖omegaExtension h‖ ≤ Real.sqrt 276 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  refine jetEmbed_dense.induction_on z
    (isClosed_le (omegaExtension h).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro x
  change ‖(omegaJets h).extend jetEmbed jetEmbed_dense _ (jetEmbed x)‖ ≤ _
  rw [ContinuousLinearMap.extend_eq]
  change ‖omegaJetsLinear x‖ ≤ Real.sqrt 276 * ‖jetEmbedLinear x‖
  rw [jetEmbedLinear_norm]
  exact omegaJetsLinear_bound h x

theorem omega2Bound (h : IAngular) : Omega2Bound := by
  intro z
  rw [Omega2_eq_extension h]
  have hb := (omegaExtension h).le_of_opNorm_le (omegaExtension_norm h) z
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 276)
  have hm : 0 ≤ Real.sqrt 276 * ‖z‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hp := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, hs] at hp
  exact hp

theorem omega2ExtensionExistsUnique (h : IAngular) : Omega2ExtensionExistsUnique := by
  refine ⟨omegaExtension h, ?_, ?_⟩
  · exact ⟨fun z => (Omega2_eq_extension h z).symm, omegaExtension_core h,
      omegaExtension_norm h⟩
  · intro O hO
    exact continuousExtension_unique O (omegaExtension h) hO.2.1 (omegaExtension_core h)

end KWKerRealISpecOmegaExtend726
