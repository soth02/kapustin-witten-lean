import A3OrdinaryParametrix
import A3HolderRows
import A3HolderWeight
import A3GrowthIteration

noncomputable section
namespace KWA3OrdinaryStep
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWAlignedAugmentedSource
open KWA1Operator KWA1BackgroundInteraction KWA3StaticCommutator KWA3HolderSpace
open KWA3HolderRows KWA3HolderWeight KWA3OrdinaryParametrix KWA3GrowthIteration Set
open scoped ContDiff

/-- Literal smooth cutoff data, including the actual derivative in the
commutator. Existence of a patch family is not asserted by this definition. -/
structure OrdinaryCutoff (outer inner : Set Point) (gamma : ℝ) where
  chi : Point → ℝ
  smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) chi halfSpace
  equals_one : ∀ p ∈ inner, chi p=1
  supported : SupportedInHalfSpace outer chi
  gradient_supported : SupportedInHalfSpace outer (cutoffGradient chi)
  holder : WeightedHolderOn outer 0 gamma chi
  gradient_holder : WeightedHolderOn outer 0 gamma (cutoffGradient chi)

theorem four_sources_supported (outer inner : Set Point) (gamma : ℝ)
    (c : OrdinaryCutoff outer inner gamma) (B R v : Correction) :
    SupportedInHalfSpace outer (localizedSource c.chi B) ∧
    SupportedInHalfSpace outer (localizedQuadratic c.chi v) ∧
    SupportedInHalfSpace outer (localizedBackground c.chi R B v) ∧
    SupportedInHalfSpace outer (localizedCommutator c.chi v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp ho
    simp only [localizedSource,c.supported p hp ho,zero_smul,neg_zero]
  · intro p hp ho
    simp only [localizedQuadratic,c.supported p hp ho,zero_smul,neg_zero]
  · intro p hp ho
    simp only [localizedBackground,c.supported p hp ho,zero_smul]
  · intro p hp ho
    change boundedCommutator (cutoffGradient c.chi p) (correctionValue v p)=0
    rw [c.gradient_supported p hp ho,map_zero]
    rfl

theorem actual_cutoff_equation (outer inner : Set Point) (gamma : ℝ)
    (c : OrdinaryCutoff outer inner gamma) (B R v : Correction)
    (hB : SmoothCorrection B) (hv : SmoothCorrection v)
    (he : EqOn (augmentedSource B v) 0 halfSpace) :
    EqOn (physicalLinear R (scalarMultiply c.chi v))
      (fun p => localizedSource c.chi B p+localizedQuadratic c.chi v p+
        localizedBackground c.chi R B v p+localizedCommutator c.chi v p) halfSpace := by
  have ho : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  intro p hp
  exact localized_equation_four_sources B R v c.chi p
    (((c.smooth p hp).differentiableWithinAt (by simp)).differentiableAt (ho.mem_nhds hp))
    (((hB p hp).differentiableWithinAt (by simp)).differentiableAt (ho.mem_nhds hp))
    (((hv p hp).differentiableWithinAt (by simp)).differentiableAt (ho.mem_nhds hp)) (he hp)

/-- One actual improvement step, conditional on the fixed linear calculus
and its concrete domain identity. The nonlinear field, all eight equations,
cutoff, source and background are the literal ones. No improved field bound
is supplied as a hypothesis. -/
theorem actual_improvement (B R v : Correction) (lambda gamma beta a mu : ℝ)
    (outer inner : Set Point) (P : LocalOrdinaryParametrix R lambda gamma outer inner)
    (c : OrdinaryCutoff outer inner gamma)
    (hlo : lambda < mu) (hhi : mu < 1)
    (hB : SmoothCorrection B) (hv : SmoothCorrection v)
    (he : EqOn (augmentedSource B v) 0 halfSpace)
    (hdomain : OrdinaryDomainData outer lambda (scalarMultiply c.chi v))
    (hsource : WeightedHolderOn outer (beta-2) gamma (augmentedSource B 0))
    (hbackground : WeightedHolderOn outer (beta-1) gamma (correctionValue (R-B)))
    (hcurrent : WeightedHolderOn outer a gamma (correctionValue v))
    (h0 : mu ≤ beta-1) (h1 : mu ≤ 2*a+1)
    (h2 : mu ≤ a+beta) (h3 : mu ≤ a+1) :
    WeightedHolderOn inner mu gamma (correctionValue v) := by
  have hs := four_sources_supported outer inner gamma c B R v
  have f0 := weightedHolder_lower_weight P.outer_height (by linarith only [h0] : mu-1 ≤ beta-2)
    P.gamma_pos P.gamma_le_one (source_holder B P.outer_height c.holder hsource)
  have f1 := weightedHolder_lower_weight P.outer_height (by linarith only [h1] : mu-1 ≤ 2*a)
    P.gamma_pos P.gamma_le_one (quadratic_holder v P.outer_height c.holder hcurrent)
  have f2 := weightedHolder_lower_weight P.outer_height (by linarith only [h2] : mu-1 ≤ a+beta-1)
    P.gamma_pos P.gamma_le_one (background_holder R B v P.outer_height c.holder hbackground hcurrent)
  have f3 := weightedHolder_lower_weight P.outer_height (by linarith only [h3] : mu-1 ≤ a)
    P.gamma_pos P.gamma_le_one (commutator_holder v P.outer_height c.gradient_holder hcurrent)
  have h := four_term_gain R (scalarMultiply c.chi v) lambda gamma mu outer inner P hlo hhi
    hdomain _ _ _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 f0 f1 f2 f3
      (actual_cutoff_equation outer inner gamma c B R v hB hv he)
  apply weightedHolder_congrOn h
  intro p hp
  change (c.chi p • v.1 p,c.chi p • v.2 p)=(v.1 p,v.2 p)
  rw [c.equals_one p hp,one_smul,one_smul]

end KWA3OrdinaryStep
