import KerRealISpec721
import KerRealIRellichIBochner721
import KerRealISymmetryExt721
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Written specification, NOT a theorem module. Every Prop below is a proof
obligation, never an axiom. DOMAIN-722.md supplies the Written arguments.
The two successor cards must construct/prove these objects and facts in Lean.
In particular, a definition of ISpec722 or IBochner722 is not a proof of it. -/
set_option autoImplicit false
noncomputable section
namespace KWKerRealDomain722
open Set MeasureTheory Filter
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped Topology ContDiff RealInnerProductSpace

abbrev LS := AngularL2
abbrev Jets := KWKerRealISpec721.JetL2

noncomputable def HSsub : Submodule ℝ Jets :=
  (Submodule.span ℝ (Set.range KWKerRealISpec721.coreJet)).topologicalClosure
noncomputable instance jetsComplete : CompleteSpace Jets :=
  Pi.complete (α := fun _ : Fin 4 => LS)

abbrev HS := ↥HSsub

noncomputable def HScomplete : CompleteSpace HS :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

noncomputable def coreEmbed (xi : Core) : HS :=
  ⟨KWKerRealISpec721.coreJet xi,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨xi, rfl⟩)⟩

noncomputable def iS : HS →L[ℝ] LS :=
  (PiLp.proj 2 (fun _ : Fin 4 => LS) 0).comp HSsub.subtypeL

noncomputable def JetClosable : Prop :=
  ∀ (s : ℕ → Core) (g : Fin 3 → LS),
    Tendsto (fun n => coreL2 (s n)) atTop (𝓝 0) →
    (∀ i, Tendsto (fun n => KWKerRealISpec721.derivativeL2 (s n) i)
      atTop (𝓝 (g i))) → g = 0

noncomputable def InclusionInjective : Prop := Function.Injective iS

noncomputable def CompletionIdentification : Prop :=
  ∃ e : KWKerRealISpec721.HS ≃ᵢ HS,
    ∀ xi : Core, e (KWKerRealISpec721.ofCore xi) = coreEmbed xi

noncomputable def SourceNormComparison : Prop :=
  IAngular → ∀ xi : Core,
    energy2 xi ≤ ‖coreEmbed xi‖ ^ 2 ∧
    ‖coreEmbed xi‖ ^ 2 ≤ (3/2 : ℝ) * energy2 xi

/- The filter describes ALL core jets approaching z, not a chosen sequence.
Written closeness and the 276 bound prove it is nontrivial and has a unique
image limit. Omega2Limit is the explicit obligation excluding a fallback
interpretation of limUnder. No Lean analytic proof is claimed by this def. -/
noncomputable def coreApproach (z : HS) : Filter KWKerRealISpec721.CoreH :=
  Filter.comap (fun x => KWKerRealISpec721.coreJet x.toCore) (𝓝 z.val)

noncomputable def Omega2 (z : HS) : LS :=
  limUnder (coreApproach z) (fun x => omegaL2 x.toCore)

noncomputable def Omega2Limit : Prop :=
  ∀ z : HS, NeBot (coreApproach z) ∧
    Tendsto (fun x : KWKerRealISpec721.CoreH => omegaL2 x.toCore)
      (coreApproach z) (𝓝 (Omega2 z))

noncomputable def Omega2CoreAgreement : Prop :=
  ∀ xi : Core, Omega2 (coreEmbed xi) = omegaL2 xi

noncomputable def Omega2Bound : Prop :=
  ∀ z : HS, ‖Omega2 z‖ ^ 2 ≤ (276 : ℝ) * ‖z‖ ^ 2

noncomputable def Omega2ExtensionSpec (O : HS →L[ℝ] LS) : Prop :=
  (∀ z : HS, O z = Omega2 z) ∧
  (∀ xi : Core, O (coreEmbed xi) = omegaL2 xi) ∧
  ‖O‖ ≤ Real.sqrt 276

noncomputable def Omega2ExtensionExistsUnique : Prop :=
  ∃! O : HS →L[ℝ] LS, Omega2ExtensionSpec O

noncomputable def ISpec722 : Prop :=
  KWKerRealImports715.NoEigenvalues (fun z : HS => iS z) Omega2

abbrev H0 := KWRellichHemisphere721.H0
abbrev L0 := KWRellichHemisphere721.L0
noncomputable def iOrdinary : H0 → L0 := KWRellichHemisphere721.inclusion

noncomputable def OrdinaryGraphComparison : Prop :=
  ∀ z : H0,
    (∑ i : Fin 3, ‖z.val.2 i‖ ^ 2) ≤ 3 * ‖z‖ ^ 2 ∧
    ‖z.val.1‖ ^ 2 + (∑ i : Fin 3, ‖z.val.2 i‖ ^ 2) ≤ 4 * ‖z‖ ^ 2

/- This is the coordinate map needed by C1-BRIDGE:74-82. It is not a
claim that the scalar H0 and the vector HS are the same type. -/
noncomputable def OrdinaryCoordinateBridge : Prop :=
  ∃ J : HS ≃L[ℝ] (Fin 8 × Fin 3 → H0),
    ∀ z : HS, ∀ k : Fin 8 × Fin 3,
      (fun p => (iS z) p k) =ᵐ[area] fun p => iOrdinary (J z k) p

abbrev SourceL2 := KWKerRealISymmetryExt721.SourceL2
noncomputable def weightedRadialMeasure : Measure ℝ :=
  KWKerRealISymmetryExt721.radialMeasure.withDensity
    (fun R => ENNReal.ofReal (R ^ 2))
abbrev SliceL2 := Lp LS 2 weightedRadialMeasure

abbrev BochnerTest := RadialTest
noncomputable def spatialModelMeasure : Measure Space := volume.restrict sourceDomain
noncomputable def D2 (f : BochnerTest) : Space → V := Xi2 f.val
noncomputable def qD (f g : BochnerTest) : ℝ :=
  ∫ q, ⟪D2 f q, D2 g q⟫ ∂spatialModelMeasure
noncomputable def qGrad (f g : BochnerTest) : ℝ :=
  ∫ q, (∑ i : Fin 3, ⟪nablaCartesian f.val q i, nablaCartesian g.val q i⟫)
    ∂spatialModelMeasure
noncomputable def qAd (f g : BochnerTest) : ℝ :=
  ∫ q, (∑ i : Fin 3,
    ⟪diagonalAd (modelHiggs q i) (f.val q),
      diagonalAd (modelHiggs q i) (g.val q)⟫) ∂spatialModelMeasure
noncomputable def qX (f g : BochnerTest) : ℝ :=
  ∫ q, ⟪f.val q, KWBochnerModel721.Xop q (g.val q)⟫ ∂spatialModelMeasure
noncomputable def IBochner722 : Prop :=
  KWKerRealImports715.BochnerIntegral KWBochnerModel721.XBound qD qGrad qAd qX

/- Explicit general-point derivative supplier. These CLMs use (x,w,y),
not the source's printed (t,z1,z2) order. No value at y=0 is claimed. -/
noncomputable def dq (q : Space) : Space →L[ℝ] ℝ :=
  (2 * q 0) • EuclideanSpace.proj 0 +
  (2 * q 1) • EuclideanSpace.proj 1 +
  ((8/3 : ℝ) * q 2) • EuclideanSpace.proj 2
noncomputable def denom (q : Space) : ℝ := 2 * q 2 * modelQ q
noncomputable def ddenom (q : Space) : Space →L[ℝ] ℝ :=
  (2 * modelQ q) • EuclideanSpace.proj 2 + (2 * q 2) • dq q
noncomputable def numerator (q : Space) (i : Fin 3) : ℝ :=
  ![q 0 ^ 2 - q 1 ^ 2, 2 * q 0 * q 1,
    q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2] i
noncomputable def dnumerator (q : Space) (i : Fin 3) : Space →L[ℝ] ℝ :=
  ![(2 * q 0) • EuclideanSpace.proj 0 - (2 * q 1) • EuclideanSpace.proj 1,
    (2 * q 1) • EuclideanSpace.proj 0 + (2 * q 0) • EuclideanSpace.proj 1,
    (2 * q 0) • EuclideanSpace.proj 0 + (2 * q 1) • EuclideanSpace.proj 1 +
      (8 * q 2) • EuclideanSpace.proj 2] i
noncomputable def dratio (q : Space) (i : Fin 3) : Space →L[ℝ] ℝ :=
  (denom q)⁻¹ • dnumerator q i -
    (numerator q i / denom q ^ 2) • ddenom q
noncomputable def dModelHiggs (q : Space) (i : Fin 3) : Space →L[ℝ] Space :=
  ![-(dratio q 0).smulRight (sigma 0) - (dratio q 1).smulRight (sigma 1),
    (dratio q 1).smulRight (sigma 0) - (dratio q 0).smulRight (sigma 1),
    -(dratio q 2).smulRight (sigma 2)] i
noncomputable def dModelConnection (q : Space) (i : Fin 3) : Space →L[ℝ] Space :=
  ![((-(modelQ q)⁻¹) • EuclideanSpace.proj 1 +
        (q 1 / modelQ q ^ 2) • dq q).smulRight (sigma 2),
    (((modelQ q)⁻¹) • EuclideanSpace.proj 0 -
        (q 0 / modelQ q ^ 2) • dq q).smulRight (sigma 2), 0] i
noncomputable def ModelHiggsDerivativeSupplier : Prop :=
  ∀ (q : Space), 0 < q 2 → ∀ i : Fin 3,
    HasFDerivAt (fun z => modelHiggs z i) (dModelHiggs q i) q
noncomputable def ModelConnectionDerivativeSupplier : Prop :=
  ∀ (q : Space), 0 < q 2 → ∀ i : Fin 3,
    HasFDerivAt (fun z => modelConnection z i) (dModelConnection q i) q

end KWKerRealDomain722
