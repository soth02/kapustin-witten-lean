import A3HolderSpace
import A3WeightedDomainEntry
import A3CutoffPhysical

noncomputable section
namespace KWA3OrdinaryParametrix
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWAlignedAugmentedSource
open KWA1Operator KWA1BackgroundInteraction KWA3HolderSpace KWA3WeightedDomainEntry Set
open scoped ContDiff ENNReal

abbrev Source := Point → Value
abbrev StateField := Point → State

/-- Support is relative to the physical open half-space. Arbitrary ambient
values on or below its boundary cannot affect this condition. -/
def SupportedInHalfSpace {E : Type*} [Zero E] (Ω : Set Point) (f : Point → E) : Prop :=
  ∀ p ∈ halfSpace, p ∉ Ω → f p=0

def CompactTangentialSupport (f : StateField) : Prop :=
  ∃ K : Set BoundaryPoint, IsCompact K ∧
    ∀ p ∈ halfSpace, boundaryPoint p ∉ K → f p=0

/-- Concrete smooth, supported, weighted first-jet data. This is NOT a
definition of MW's closed operator domain: identification with that source
realization is part of the explicitly assumed left identity below. -/
def OrdinaryDomainData (Ω : Set Point) (lambda : ℝ) (w : Correction) : Prop :=
  SmoothCorrection w ∧ SupportedInHalfSpace Ω (correctionValue w) ∧
    CompactTangentialSupport (correctionValue w) ∧ ordinaryWeightedIntegral lambda 1 w < ⊤

/-- The explicit domain-data integral is supplied by physical finite energy;
identification with a parametrix realization remains in its left identity. -/
theorem domainData_of_finiteEnergy (Ω : Set Point) (lambda : ℝ) (w : Correction)
    (hlambda : lambda ≤ 1/2) (hw : SmoothCorrection w)
    (hs : SupportedInHalfSpace Ω (correctionValue w))
    (hc : CompactTangentialSupport (correctionValue w)) (hE : FiniteEnergy w) :
    OrdinaryDomainData Ω lambda w :=
  ⟨hw,hs,hc,integral_finite lambda 1 w (by norm_num) hlambda hE⟩

/-- A precise unproved linear-calculus input. The reference operator is the
literal physical eight-row operator. One fixed pair G,R is used. No existence
of this package, identification with the standard Nahm model, or source
realization is asserted by declaring this structure.

The mapping is only on the explicit weighted Holder class, not arbitrary
pointwise growth. Equality off the half-space is immaterial. The left
identity's domain implication is a named load-bearing assumption. -/
structure LocalOrdinaryParametrix (reference : Correction) (lambda gamma : ℝ)
    (outer inner : Set Point) where
  green : Source →ₗ[ℝ] StateField
  remainder : StateField →ₗ[ℝ] StateField
  gamma_pos : 0 < gamma
  gamma_le_one : gamma ≤ 1
  outer_height : HeightPatch outer
  inner_subset : inner ⊆ outer
  respects_halfSpace : ∀ f g : Source, EqOn f g halfSpace → EqOn (green f) (green g) halfSpace
  left_identity : ∀ w : Correction, OrdinaryDomainData outer lambda w →
    EqOn (green (physicalLinear reference w))
      (fun p => correctionValue w p-remainder (correctionValue w) p) halfSpace
  gain : ∀ mu : ℝ, lambda < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace outer f → WeightedHolderOn outer (mu-1) gamma f →
      WeightedHolderOn inner mu gamma (green f)
  remainder_gain : ∀ mu : ℝ, lambda < mu → mu < 1 → ∀ w : Correction,
    OrdinaryDomainData outer lambda w →
      WeightedHolderOn inner mu gamma (remainder (correctionValue w))

theorem weightedHolder_congrOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Point} {a gamma : ℝ} {f g : Point → E}
    (hf : WeightedHolderOn Ω a gamma f) (he : EqOn f g Ω) :
    WeightedHolderOn Ω a gamma g := by
  obtain ⟨C,hC,hval,hdiff⟩ := hf
  refine ⟨C,hC,?_,?_⟩
  · intro p hp
    simpa only [normalizedField,←he hp] using hval p hp
  · intro p hp q hq hd
    simpa only [normalizedField,←he hp,←he hq] using hdiff p hp q hq hd

/-- The fixed left identity and linearity assemble all four localized terms.
Neither the identity nor any improved field bound is proved by this algebra. -/
theorem four_term_reconstruction (R w : Correction) (lambda gamma : ℝ)
    (outer inner : Set Point) (P : LocalOrdinaryParametrix R lambda gamma outer inner)
    (hw : OrdinaryDomainData outer lambda w) (f0 f1 f2 f3 : Source)
    (he : EqOn (physicalLinear R w) (fun p => f0 p+f1 p+f2 p+f3 p) halfSpace) :
    EqOn (correctionValue w)
      (fun p => P.remainder (correctionValue w) p+
        P.green f0 p+P.green f1 p+P.green f2 p+P.green f3 p) halfSpace := by
  have hg := P.respects_halfSpace _ _ he
  have hl := P.left_identity w hw
  intro p hp
  have hh := (hl hp).symm.trans (hg hp)
  change correctionValue w p-P.remainder (correctionValue w) p=
    P.green (f0+f1+f2+f3) p at hh
  simp only [map_add,Pi.add_apply] at hh
  change correctionValue w p = _
  calc
    correctionValue w p = P.remainder (correctionValue w) p +
      (correctionValue w p-P.remainder (correctionValue w) p) := by abel
    _ = P.remainder (correctionValue w) p +
      (P.green f0 p+P.green f1 p+P.green f2 p+P.green f3 p) := by rw [hh]
    _ = _ := by abel_nf

theorem four_term_gain (R w : Correction) (lambda gamma mu : ℝ)
    (outer inner : Set Point) (P : LocalOrdinaryParametrix R lambda gamma outer inner)
    (hlo : lambda < mu) (hhi : mu < 1) (hw : OrdinaryDomainData outer lambda w)
    (f0 f1 f2 f3 : Source)
    (hs0 : SupportedInHalfSpace outer f0) (hs1 : SupportedInHalfSpace outer f1)
    (hs2 : SupportedInHalfSpace outer f2) (hs3 : SupportedInHalfSpace outer f3)
    (hf0 : WeightedHolderOn outer (mu-1) gamma f0)
    (hf1 : WeightedHolderOn outer (mu-1) gamma f1)
    (hf2 : WeightedHolderOn outer (mu-1) gamma f2)
    (hf3 : WeightedHolderOn outer (mu-1) gamma f3)
    (he : EqOn (physicalLinear R w) (fun p => f0 p+f1 p+f2 p+f3 p) halfSpace) :
    WeightedHolderOn inner mu gamma (correctionValue w) := by
  have h := weightedHolder_add (weightedHolder_add (weightedHolder_add
    (weightedHolder_add (P.remainder_gain mu hlo hhi w hw) (P.gain mu hlo hhi f0 hs0 hf0))
      (P.gain mu hlo hhi f1 hs1 hf1)) (P.gain mu hlo hhi f2 hs2 hf2))
        (P.gain mu hlo hhi f3 hs3 hf3)
  apply weightedHolder_congrOn h
  intro p hp
  exact (four_term_reconstruction R w lambda gamma outer inner P hw f0 f1 f2 f3 he
    ((P.outer_height p (P.inner_subset hp)).1)).symm

end KWA3OrdinaryParametrix
