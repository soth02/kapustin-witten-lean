import DomainSignatures722

set_option autoImplicit false
noncomputable section
namespace KWKerRealISpecHilbert722
open Set MeasureTheory Filter
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWKerRealDomain722
open scoped Topology ContDiff RealInnerProductSpace

noncomputable instance hsComplete : CompleteSpace HS := HScomplete

noncomputable def hsInnerProduct : InnerProductSpace ℝ HS := inferInstance

theorem iS_coreEmbed (xi : Core) : iS (coreEmbed xi) = coreL2 xi := rfl

theorem coreEmbed_norm_sq (xi : Core) :
    ‖coreEmbed xi‖ ^ 2 = mass2 xi + energy2 xi :=
  KWKerRealISpec721.coreJet_norm_sq xi

theorem iS_norm_le (z : HS) : ‖iS z‖ ≤ ‖z‖ :=
  PiLp.norm_apply_le z.val 0

theorem iS_lipschitz : LipschitzWith 1 iS := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using iS_norm_le (x-y)

theorem coreEmbed_zero : coreEmbed zeroCore = 0 := by
  apply Subtype.ext
  exact KWKerRealISpec721.coreJet_zero

theorem coreEmbed_injective : Function.Injective coreEmbed := by
  intro x y h
  exact KWKerRealISpec721.coreJet_injective (congrArg Subtype.val h)

theorem coreEmbed_witness_image_nonzero : iS (coreEmbed coreWitness) ≠ 0 :=
  coreL2_witness_nonzero

theorem coreEmbed_witness_nonzero : coreEmbed coreWitness ≠ 0 := by
  intro h
  apply coreEmbed_witness_image_nonzero
  rw [h, map_zero]

theorem sourceNormComparison : SourceNormComparison := by
  intro h xi
  exact KWKerRealISpec721.coreJet_source_comparison h xi

/-- The identity operator on the fixed completed carrier has the forbidden
eigenvalue 1 at the actual compact-core witness. This is an exported-schema
control, independent of the still-unproved Omega2 limit obligation. -/
theorem identity_spectral_mutant_false :
    ¬ KWKerRealImports715.NoEigenvalues (fun z : HS => iS z) (fun z => iS z) := by
  intro h
  have hz := h 1 (by norm_num) (by norm_num) (coreEmbed coreWitness) (by simp)
  exact coreEmbed_witness_nonzero hz

noncomputable def addCore (xi eta : Core) : Core :=
  ⟨fun p => xi.val p + eta.val p, by
    refine ⟨⟨fun q => ambientExtension xi q + ambientExtension eta q,
      (ambientExtension_smooth xi).add (ambientExtension_smooth eta), ?_⟩,
      HasCompactSupport.of_compactSpace _, ?_⟩
    · intro p
      simp only [ambientExtension_restrict]
    · exact tsupport_add.trans (union_subset xi.property.2.2 eta.property.2.2)⟩

noncomputable def smulCore (c : ℝ) (xi : Core) : Core :=
  ⟨fun p => c • xi.val p, by
    refine ⟨⟨fun q => c • ambientExtension xi q,
      (ambientExtension_smooth xi).const_smul c, ?_⟩,
      HasCompactSupport.of_compactSpace _, ?_⟩
    · intro p
      simp only [ambientExtension_restrict]
    · exact (tsupport_smul_subset_right (fun _ => c) xi.val).trans xi.property.2.2⟩

theorem diagonalAd_add_right (a : Space) (v w : V) :
    diagonalAd a (v+w) = diagonalAd a v + diagonalAd a w := by
  ext ⟨k,i⟩
  fin_cases i <;> simp [diagonalAd, taubesBracket] <;> ring

theorem diagonalAd_smul_right (a : Space) (c : ℝ) (v : V) :
    diagonalAd a (c • v) = c • diagonalAd a v := by
  ext ⟨k,i⟩
  fin_cases i <;> simp [diagonalAd, taubesBracket] <;> ring

theorem nablaS_addCore (xi eta : Core) (p : Sphere) (i : Fin 3) :
    nablaS (addCore xi eta) p i = nablaS xi p i + nablaS eta p i := by
  rw [nablaS_with_any_extension (addCore xi eta)
    ((ambientExtension_smooth xi).add (ambientExtension_smooth eta))
    (fun q => by simp only [ambientExtension_restrict]; rfl)]
  rw [fderiv_add ((ambientExtension_smooth xi).differentiable (by simp) p.val)
    ((ambientExtension_smooth eta).differentiable (by simp) p.val)]
  simp only [ContinuousLinearMap.add_apply, addCore, diagonalAd_add_right, nablaS]
  abel

theorem nablaS_smulCore (c : ℝ) (xi : Core) (p : Sphere) (i : Fin 3) :
    nablaS (smulCore c xi) p i = c • nablaS xi p i := by
  rw [nablaS_with_any_extension (smulCore c xi)
    ((ambientExtension_smooth xi).const_smul c)
    (fun q => by simp only [ambientExtension_restrict]; rfl)]
  rw [fderiv_const_smul ((ambientExtension_smooth xi).differentiable (by simp) p.val) c]
  simp only [ContinuousLinearMap.smul_apply, smulCore, diagonalAd_smul_right,
    nablaS, smul_add]

theorem continuousL2_add (f g : Sphere → V) (hf : Continuous f) (hg : Continuous g) :
    continuousL2 (fun p => f p + g p) (hf.add hg) =
      continuousL2 f hf + continuousL2 g hg := rfl

theorem continuousL2_smul (c : ℝ) (f : Sphere → V) (hf : Continuous f) :
    continuousL2 (fun p => c • f p) (continuous_const.smul hf) =
      c • continuousL2 f hf := rfl

theorem coreL2_addCore (xi eta : Core) :
    coreL2 (addCore xi eta) = coreL2 xi + coreL2 eta := rfl

theorem coreL2_smulCore (c : ℝ) (xi : Core) :
    coreL2 (smulCore c xi) = c • coreL2 xi := rfl

theorem derivativeL2_addCore (xi eta : Core) (i : Fin 3) :
    KWKerRealISpec721.derivativeL2 (addCore xi eta) i =
      KWKerRealISpec721.derivativeL2 xi i + KWKerRealISpec721.derivativeL2 eta i := by
  unfold KWKerRealISpec721.derivativeL2
  simp_rw [nablaS_addCore]
  rfl

theorem derivativeL2_smulCore (c : ℝ) (xi : Core) (i : Fin 3) :
    KWKerRealISpec721.derivativeL2 (smulCore c xi) i =
      c • KWKerRealISpec721.derivativeL2 xi i := by
  unfold KWKerRealISpec721.derivativeL2
  simp_rw [nablaS_smulCore]
  rfl

theorem coreJet_addCore (xi eta : Core) :
    KWKerRealISpec721.coreJet (addCore xi eta) =
      KWKerRealISpec721.coreJet xi + KWKerRealISpec721.coreJet eta := by
  ext i
  fin_cases i <;> simp [KWKerRealISpec721.coreJet, coreL2_addCore, derivativeL2_addCore]

theorem coreJet_smulCore (c : ℝ) (xi : Core) :
    KWKerRealISpec721.coreJet (smulCore c xi) = c • KWKerRealISpec721.coreJet xi := by
  ext i
  fin_cases i <;> simp [KWKerRealISpec721.coreJet, coreL2_smulCore, derivativeL2_smulCore]

/-- Span introduces no additional jets; the original compact Core is already
closed under the two operations used by the span. -/
noncomputable def jetRange : Submodule ℝ Jets where
  carrier := Set.range KWKerRealISpec721.coreJet
  zero_mem' := ⟨zeroCore, KWKerRealISpec721.coreJet_zero⟩
  add_mem' := by
    rintro _ _ ⟨xi, rfl⟩ ⟨eta, rfl⟩
    exact ⟨addCore xi eta, coreJet_addCore xi eta⟩
  smul_mem' := by
    rintro c _ ⟨xi, rfl⟩
    exact ⟨smulCore c xi, coreJet_smulCore c xi⟩

theorem span_coreJet_eq :
    Submodule.span ℝ (Set.range KWKerRealISpec721.coreJet) = jetRange := by
  change Submodule.span ℝ (jetRange : Set Jets) = jetRange
  exact Submodule.span_eq jetRange

theorem jetRange_witness_mem : KWKerRealISpec721.coreJet coreWitness ∈ jetRange :=
  ⟨coreWitness, rfl⟩

/-- An independently prescribed derivative over a zero value is not an exact
core jet. Nonmembership in the *closed* HS is a stronger, unproved assertion. -/
noncomputable def verticalJet : Jets :=
  (WithLp.equiv 2 (Fin 4 → LS)).symm ![0, coreL2 coreWitness, 0, 0]

theorem verticalJet_not_jetRange : verticalJet ∉ jetRange := by
  rintro ⟨xi, hxi⟩
  have hm : coreL2 xi = coreL2 zeroCore := by
    rw [coreL2_zero]
    exact congrArg (fun v : Jets => v 0) hxi
  have hz : xi = zeroCore := KWKerRealISpec721.coreL2_injective hm
  rw [hz, KWKerRealISpec721.coreJet_zero] at hxi
  have h := congrArg (fun v : Jets => v 1) hxi
  have : coreL2 coreWitness = 0 := by
    change (0 : LS) = coreL2 coreWitness at h
    exact h.symm
  exact coreL2_witness_nonzero this

theorem hs_coe_eq_closure_range :
    (HSsub : Set Jets) = closure (Set.range KWKerRealISpec721.coreJet) := by
  unfold HSsub
  rw [span_coreJet_eq, Submodule.topologicalClosure_coe]
  rfl

theorem coreEmbed_dense : DenseRange coreEmbed := by
  intro z
  rw [closure_subtype]
  have he : Subtype.val '' Set.range coreEmbed = Set.range KWKerRealISpec721.coreJet := by
    ext v
    constructor
    · rintro ⟨_, ⟨xi, rfl⟩, rfl⟩
      exact ⟨xi, rfl⟩
    · rintro ⟨xi, rfl⟩
      exact ⟨coreEmbed xi, ⟨xi, rfl⟩, rfl⟩
  rw [he, ← hs_coe_eq_closure_range]
  exact z.property

noncomputable def coreHEmbed (x : KWKerRealISpec721.CoreH) : HS := coreEmbed x.toCore

theorem coreHEmbed_isometry : Isometry coreHEmbed := by
  apply Isometry.of_dist_eq
  intro x y
  rfl

/-- Unlike the unproved Omega selector, this extension is made only after its
uniform continuity has been proved, by the exact induced-distance identity. -/
noncomputable def completedEmbedding : KWKerRealISpec721.HS → HS :=
  UniformSpace.Completion.extension coreHEmbed

theorem completedEmbedding_isometry : Isometry completedEmbedding :=
  coreHEmbed_isometry.completion_extension

theorem completedEmbedding_ofCore (xi : Core) :
    completedEmbedding (KWKerRealISpec721.ofCore xi) = coreEmbed xi :=
  UniformSpace.Completion.extension_coe coreHEmbed_isometry.uniformContinuous ⟨xi⟩

theorem completedEmbedding_surjective : Function.Surjective completedEmbedding := by
  intro z
  have hr : Set.range coreEmbed ⊆ Set.range completedEmbedding := by
    rintro _ ⟨xi, rfl⟩
    exact ⟨KWKerRealISpec721.ofCore xi, completedEmbedding_ofCore xi⟩
  have hc : IsClosed (Set.range completedEmbedding) :=
    completedEmbedding_isometry.isClosedEmbedding.isClosed_range
  exact closure_minimal hr hc (coreEmbed_dense z)

noncomputable def completionEquiv : KWKerRealISpec721.HS ≃ᵢ HS where
  toEquiv := Equiv.ofBijective completedEmbedding
    ⟨completedEmbedding_isometry.injective, completedEmbedding_surjective⟩
  isometry_toFun := completedEmbedding_isometry

theorem completionIdentification : CompletionIdentification :=
  ⟨completionEquiv, completedEmbedding_ofCore⟩

theorem completedEmbedding_inclusion (x : KWKerRealISpec721.HS) :
    iS (completedEmbedding x) = KWKerRealISpec721.inclusion x := by
  apply UniformSpace.Completion.ext'
    (iS.continuous.comp completedEmbedding_isometry.continuous)
    KWKerRealISpec721.inclusion_continuous
  intro a
  exact (congrArg iS (completedEmbedding_ofCore a.toCore)).trans
    (KWKerRealISpec721.inclusion_ofCore a.toCore).symm

end KWKerRealISpecHilbert722
