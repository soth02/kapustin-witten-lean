import ISpecHilbert722

set_option autoImplicit false
noncomputable section
namespace KWKerRealISpecOmegaExt722
open Set Filter
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealDomain722
open KWKerRealISpecHilbert722
open scoped Topology

theorem frameCore_addCore (e : ℝ) (xi eta : Core) :
    frameCore e (addCore xi eta) = addCore (frameCore e xi) (frameCore e eta) := by
  apply Subtype.ext
  funext p
  change frame e p.val (xi.val p + eta.val p) =
    frame e p.val (xi.val p) + frame e p.val (eta.val p)
  simp only [frame, map_add, smul_add]
  abel

theorem frameCore_smulCore (e c : ℝ) (xi : Core) :
    frameCore e (smulCore c xi) = smulCore c (frameCore e xi) := by
  apply Subtype.ext
  funext p
  change frame e p.val (c • xi.val p) = c • frame e p.val (xi.val p)
  simp only [frame, map_smul, smul_add, smul_smul, mul_comm]

theorem higgsAction_addCore (xi eta : Core) (p : Sphere) (i : Fin 3) :
    higgsAction (addCore xi eta) p i = higgsAction xi p i + higgsAction eta p i := by
  simp only [higgsAction, addCore, smul_add, diagonalAd_add_right]

theorem higgsAction_smulCore (c : ℝ) (xi : Core) (p : Sphere) (i : Fin 3) :
    higgsAction (smulCore c xi) p i = c • higgsAction xi p i := by
  change diagonalAd (scaledHiggs p i) ((tau p)⁻¹ • (c • xi.val p)) = _
  rw [smul_comm (tau p)⁻¹ c, diagonalAd_smul_right]
  rfl

theorem angularOriginal_addCore (xi eta : Core) :
    angularOriginal (addCore xi eta) = angularOriginal xi + angularOriginal eta := by
  funext p
  simp only [angularOriginal, nablaS_addCore, higgsAction_addCore, map_add, Pi.add_apply]
  abel

theorem angularOriginal_smulCore (c : ℝ) (xi : Core) :
    angularOriginal (smulCore c xi) = c • angularOriginal xi := by
  funext p
  simp only [angularOriginal, nablaS_smulCore, higgsAction_smulCore,
    map_smul, Pi.smul_apply, smul_add]

theorem Omega_addCore (xi eta : Core) :
    Omega (addCore xi eta) = Omega xi + Omega eta := by
  change angularOriginal (frameCore (-1) (addCore xi eta)) = _
  rw [frameCore_addCore, angularOriginal_addCore]
  rfl

theorem Omega_smulCore (c : ℝ) (xi : Core) : Omega (smulCore c xi) = c • Omega xi := by
  change angularOriginal (frameCore (-1) (smulCore c xi)) = _
  rw [frameCore_smulCore, angularOriginal_smulCore]
  rfl

theorem omegaL2_addCore (xi eta : Core) :
    omegaL2 (addCore xi eta) = omegaL2 xi + omegaL2 eta := by
  unfold omegaL2
  simp only [Omega_addCore]
  rfl

theorem omegaL2_smulCore (c : ℝ) (xi : Core) : omegaL2 (smulCore c xi) = c • omegaL2 xi := by
  unfold omegaL2
  simp only [Omega_smulCore]
  rfl

/-- This proves only the nontrivial-filter half of Omega2Limit. It makes no
claim that omegaL2 converges along this filter. -/
theorem coreApproach_neBot (z : HS) : NeBot (coreApproach z) := by
  have hr : Set.range (fun x : KWKerRealISpec721.CoreH =>
      KWKerRealISpec721.coreJet x.toCore) = Set.range KWKerRealISpec721.coreJet := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.toCore, rfl⟩
    · rintro ⟨xi, rfl⟩
      exact ⟨⟨xi⟩, rfl⟩
  have hz : z.val ∈ closure (Set.range (fun x : KWKerRealISpec721.CoreH =>
      KWKerRealISpec721.coreJet x.toCore)) := by
    rw [hr, ← hs_coe_eq_closure_range]
    exact z.property
  apply comap_neBot
  intro s hs
  obtain ⟨v, hv, x, rfl⟩ := mem_closure_iff_nhds.mp hz s hs
  exact ⟨x, hv⟩

theorem coreApproach_jet_tendsto (z : HS) :
    Tendsto (fun x : KWKerRealISpec721.CoreH => KWKerRealISpec721.coreJet x.toCore)
      (coreApproach z) (𝓝 z.val) :=
  tendsto_comap

theorem coreApproach_mass_tendsto (z : HS) :
    Tendsto (fun x : KWKerRealISpec721.CoreH => coreL2 x.toCore)
      (coreApproach z) (𝓝 (iS z)) := by
  exact ((PiLp.proj 2 (fun _ : Fin 4 => LS) 0).continuous.tendsto z.val).comp
    (coreApproach_jet_tendsto z)

/-- Density gives uniqueness, but cannot supply existence or the Omega bound. -/
theorem continuousExtension_unique (O P : HS →L[ℝ] LS)
    (hO : ∀ xi : Core, O (coreEmbed xi) = omegaL2 xi)
    (hP : ∀ xi : Core, P (coreEmbed xi) = omegaL2 xi) : O = P := by
  have he : (fun z : HS => O z) = (fun z : HS => P z) := by
    apply coreEmbed_dense.equalizer O.continuous P.continuous
    funext xi
    exact (hO xi).trans (hP xi).symm
  exact ContinuousLinearMap.ext (fun z => congrFun he z)

theorem extensionSpec_unique (O P : HS →L[ℝ] LS)
    (hO : Omega2ExtensionSpec O) (hP : Omega2ExtensionSpec P) : O = P :=
  continuousExtension_unique O P hO.2.1 hP.2.1

end KWKerRealISpecOmegaExt722
