import ISpecJetClosable730
import ISpecOmegaExtend726

set_option autoImplicit false
noncomputable section
namespace KWISpecSourceCompletion735
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealDomain722
open KWKerRealISpecHilbert722 KWKerRealISpec721
open Set Filter
open scoped Topology RealInnerProductSpace

abbrev EnergyJets := PiLp 2 (fun _ : Fin 3 => LS)

noncomputable instance energyJetsComplete : CompleteSpace EnergyJets :=
  Pi.complete (α := fun _ : Fin 3 => LS)

noncomputable def energyProjection : Jets →L[ℝ] EnergyJets :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => LS)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 3 => PiLp.proj 2 (fun _ : Fin 4 => LS) i.succ))

noncomputable def energyJet (xi : Core) : EnergyJets := energyProjection (coreJet xi)

theorem energyJet_apply (xi : Core) (i : Fin 3) :
    energyJet xi i = derivativeL2 xi i := by
  fin_cases i <;> rfl

theorem energyJet_norm_sq (xi : Core) : ‖energyJet xi‖ ^ 2 = energy2 xi := by
  have hn := coreJet_norm_sq xi
  rw [PiLp.norm_sq_eq_of_L2] at hn
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [energyJet_apply]
  have hm : ‖coreL2 xi‖ ^ 2 = mass2 xi := by
    rw [← real_inner_self_eq_norm_sq, coreL2_inner, corePairing_self]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hn ⊢
  change ‖coreL2 xi‖ ^ 2 + (‖derivativeL2 xi 0‖ ^ 2 +
    (‖derivativeL2 xi 1‖ ^ 2 + (‖derivativeL2 xi 2‖ ^ 2 + 0))) = _ at hn
  rw [hm] at hn
  change ‖derivativeL2 xi 0‖ ^ 2 +
    (‖derivativeL2 xi 1‖ ^ 2 + (‖derivativeL2 xi 2‖ ^ 2 + 0)) = energy2 xi
  linarith

noncomputable def energyRange : Submodule ℝ EnergyJets where
  carrier := Set.range energyJet
  zero_mem' := ⟨zeroCore, by simp [energyJet, coreJet_zero]⟩
  add_mem' := by
    rintro _ _ ⟨xi,rfl⟩ ⟨eta,rfl⟩
    exact ⟨addCore xi eta, by simp [energyJet, coreJet_addCore]⟩
  smul_mem' := by
    rintro c _ ⟨xi,rfl⟩
    exact ⟨smulCore c xi, by simp [energyJet, coreJet_smulCore]⟩

noncomputable def sourceSub735 : Submodule ℝ EnergyJets := energyRange.topologicalClosure
abbrev SourceHS735 := ↥sourceSub735

noncomputable instance sourceComplete : CompleteSpace SourceHS735 :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

noncomputable def sourceEmbed (xi : Core) : SourceHS735 :=
  ⟨energyJet xi, Submodule.le_topologicalClosure _ ⟨xi,rfl⟩⟩

theorem sourceEmbed_norm_sq (xi : Core) : ‖sourceEmbed xi‖ ^ 2 = energy2 xi :=
  energyJet_norm_sq xi

theorem sourceEmbed_dense : DenseRange sourceEmbed := by
  intro z
  rw [closure_subtype]
  have he : Subtype.val '' Set.range sourceEmbed = Set.range energyJet := by
    ext v
    constructor
    · rintro ⟨_,⟨xi,rfl⟩,rfl⟩; exact ⟨xi,rfl⟩
    · rintro ⟨xi,rfl⟩; exact ⟨sourceEmbed xi,⟨xi,rfl⟩,rfl⟩
  rw [he]
  change z.val ∈ closure (energyRange : Set EnergyJets)
  exact z.property

noncomputable def sourceApproach (z : SourceHS735) : Filter Core :=
  Filter.comap sourceEmbed (𝓝 z)

/-- Total selectors, defined before and independently of IAngular. Convergence
and their relation to the fixed maps are separate theorems. -/
noncomputable def sourceInclusion735 (z : SourceHS735) : LS :=
  limUnder (sourceApproach z) coreL2

noncomputable def sourceOmega735 (z : SourceHS735) : LS :=
  limUnder (sourceApproach z) omegaL2

theorem sourceApproach_neBot (z : SourceHS735) : NeBot (sourceApproach z) := by
  apply comap_neBot
  intro s hs
  obtain ⟨v,hv,xi,rfl⟩ := mem_closure_iff_nhds.mp (sourceEmbed_dense z) s hs
  exact ⟨xi,hv⟩

noncomputable def derivativeMap : KWKerRealDomain722.HS →L[ℝ] EnergyJets :=
  energyProjection.comp HSsub.subtypeL

theorem derivativeMap_core (xi : Core) : derivativeMap (coreEmbed xi) = energyJet xi := rfl

theorem derivativeMap_comparison (h : IAngular) (z : KWKerRealDomain722.HS) :
    ‖derivativeMap z‖ ^ 2 ≤ ‖z‖ ^ 2 ∧
    ‖z‖ ^ 2 ≤ (3/2 : ℝ) * ‖derivativeMap z‖ ^ 2 := by
  refine coreEmbed_dense.induction_on z ?_ ?_
  · exact (isClosed_le ((derivativeMap.continuous.norm).pow 2) (continuous_norm.pow 2)).inter
      (isClosed_le (continuous_norm.pow 2)
        (continuous_const.mul ((derivativeMap.continuous.norm).pow 2)))
  · intro xi
    rw [derivativeMap_core, energyJet_norm_sq]
    exact sourceNormComparison h xi

theorem derivativeMap_mem (z : KWKerRealDomain722.HS) : derivativeMap z ∈ sourceSub735 := by
  refine coreEmbed_dense.induction_on z ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure energyRange).preimage derivativeMap.continuous
  · intro xi
    exact (sourceEmbed xi).property

noncomputable def toSource : KWKerRealDomain722.HS →L[ℝ] SourceHS735 :=
  derivativeMap.codRestrict sourceSub735 derivativeMap_mem

theorem toSource_core (xi : Core) : toSource (coreEmbed xi) = sourceEmbed xi := rfl

theorem toSource_comparison (h : IAngular) (z : KWKerRealDomain722.HS) :
    ‖toSource z‖ ^ 2 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (3/2 : ℝ) * ‖toSource z‖ ^ 2 :=
  derivativeMap_comparison h z

theorem toSource_lower (h : IAngular) (z : KWKerRealDomain722.HS) :
    ‖z‖ ≤ 2 * ‖toSource z‖ := by
  have hb := (toSource_comparison h z).2
  have hn := norm_nonneg (toSource z)
  have hz := norm_nonneg z
  nlinarith [sq_nonneg ‖toSource z‖]

theorem toSource_anti (h : IAngular) : AntilipschitzWith 2 toSource :=
  toSource.antilipschitz_of_bound (toSource_lower h)

theorem toSource_surjective (h : IAngular) : Function.Surjective toSource := by
  intro z
  have hr : Set.range sourceEmbed ⊆ Set.range toSource := by
    rintro _ ⟨xi,rfl⟩
    exact ⟨coreEmbed xi,toSource_core xi⟩
  exact closure_minimal hr ((toSource_anti h).isClosed_range toSource.uniformContinuous)
    (sourceEmbed_dense z)

noncomputable def sourceEquiv (h : IAngular) : SourceHS735 ≃L[ℝ] KWKerRealDomain722.HS :=
  let e := LinearEquiv.ofBijective toSource.toLinearMap
    ⟨(toSource_anti h).injective,toSource_surjective h⟩
  (e.toContinuousLinearEquivOfBounds 1 2
    (fun z => by
      change ‖toSource z‖ ≤ 1 * ‖z‖
      have hb := (toSource_comparison h z).1
      nlinarith [norm_nonneg (toSource z),norm_nonneg z])
    (fun z => by
      have hb := toSource_lower h (e.symm z)
      simpa only [show toSource (e.symm z) = z from e.apply_symm_apply z] using hb)).symm

theorem sourceEquiv_core (h : IAngular) (xi : Core) :
    sourceEquiv h (sourceEmbed xi) = coreEmbed xi := by
  apply (toSource_anti h).injective
  exact (sourceEquiv h).symm_apply_apply (sourceEmbed xi) |>.trans (toSource_core xi).symm

theorem sourceEquiv_comparison (h : IAngular) (z : SourceHS735) :
    ‖z‖ ^ 2 ≤ ‖sourceEquiv h z‖ ^ 2 ∧
    ‖sourceEquiv h z‖ ^ 2 ≤ (3/2 : ℝ) * ‖z‖ ^ 2 := by
  have hb := toSource_comparison h (sourceEquiv h z)
  have he : toSource (sourceEquiv h z) = z := (sourceEquiv h).symm_apply_apply z
  simpa only [he] using hb

theorem sourceInclusion_commutes (h : IAngular) (z : SourceHS735) :
    sourceInclusion735 z = iS (sourceEquiv h z) := by
  letI := sourceApproach_neBot z
  have ht := ((iS.comp (sourceEquiv h).toContinuousLinearMap).continuous.tendsto z).comp
    (show Tendsto sourceEmbed (sourceApproach z) (𝓝 z) from tendsto_comap)
  have ht' : Tendsto coreL2 (sourceApproach z) (𝓝 (iS (sourceEquiv h z))) := by
    change Tendsto (fun xi => iS (sourceEquiv h (sourceEmbed xi)))
      (sourceApproach z) (𝓝 (iS (sourceEquiv h z))) at ht
    simpa only [sourceEquiv_core, iS_coreEmbed] using ht
  exact ht'.limUnder_eq

theorem sourceOmega_commutes (h : IAngular) (z : SourceHS735) :
    sourceOmega735 z = Omega2 (sourceEquiv h z) := by
  letI := sourceApproach_neBot z
  have ht := ((KWKerRealISpecOmegaExtend726.omegaExtension h).continuous.comp
    (sourceEquiv h).continuous).tendsto z |>.comp
    (show Tendsto sourceEmbed (sourceApproach z) (𝓝 z) from tendsto_comap)
  have ht' : Tendsto omegaL2 (sourceApproach z)
      (𝓝 (KWKerRealISpecOmegaExtend726.omegaExtension h (sourceEquiv h z))) := by
    change Tendsto (fun xi => KWKerRealISpecOmegaExtend726.omegaExtension h
      (sourceEquiv h (sourceEmbed xi))) (sourceApproach z)
      (𝓝 (KWKerRealISpecOmegaExtend726.omegaExtension h (sourceEquiv h z))) at ht
    simpa only [sourceEquiv_core,
      KWKerRealISpecOmegaExtend726.omegaExtension_core] using ht
  exact ht'.limUnder_eq.trans (KWKerRealISpecOmegaExtend726.Omega2_eq_extension h _).symm

noncomputable def SourceEnergyIdentification735 : Prop :=
  ∃ e : SourceHS735 ≃L[ℝ] KWKerRealDomain722.HS,
    (∀ xi : Core, e (sourceEmbed xi) = coreEmbed xi) ∧
    (∀ z, ‖z‖ ^ 2 ≤ ‖e z‖ ^ 2 ∧ ‖e z‖ ^ 2 ≤ (3/2 : ℝ) * ‖z‖ ^ 2) ∧
    (∀ z, sourceInclusion735 z = iS (e z)) ∧
    (∀ z, sourceOmega735 z = Omega2 (e z))

theorem sourceEnergyIdentification (h : IAngular) : SourceEnergyIdentification735 :=
  ⟨sourceEquiv h,sourceEquiv_core h,sourceEquiv_comparison h,
    sourceInclusion_commutes h,sourceOmega_commutes h⟩

theorem sourceInclusion_core (h : IAngular) (xi : Core) :
    sourceInclusion735 (sourceEmbed xi) = coreL2 xi := by
  rw [sourceInclusion_commutes h,sourceEquiv_core,iS_coreEmbed]

end KWISpecSourceCompletion735
