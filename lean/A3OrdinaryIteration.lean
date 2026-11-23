import A3OrdinaryStep
import A3HolderCollar

noncomputable section
namespace KWA3OrdinaryIteration
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy KWAlignedAugmentedSource
open KWA1Operator KWA1BackgroundInteraction KWA3StaticCommutator KWA3HolderSpace
open KWA3HolderRows KWA3OrdinaryParametrix KWA3OrdinaryStep KWA3GrowthIteration Set

/-- One fixed pair of linear maps on a finite family of shrinking patches.
Every analytic clause is visible. This is a conditional interface, not a
constructed ordinary parametrix or a model-domain identification. -/
structure FixedOrdinaryCalculus (R : Correction) (lambda gamma : ℝ)
    (patch : ℕ → Set Point) (N : ℕ) where
  green : Source →ₗ[ℝ] StateField
  remainder : StateField →ₗ[ℝ] StateField
  gamma_pos : 0 < gamma
  gamma_le_one : gamma ≤ 1
  height : ∀ n ≤ N, HeightPatch (patch n)
  nested : ∀ n < N, patch (n+1) ⊆ patch n
  respects_halfSpace : ∀ f g : Source, EqOn f g halfSpace → EqOn (green f) (green g) halfSpace
  left_identity : ∀ n < N, ∀ w : Correction, OrdinaryDomainData (patch n) lambda w →
    EqOn (green (physicalLinear R w))
      (fun p => correctionValue w p-remainder (correctionValue w) p) halfSpace
  gain : ∀ n < N, ∀ mu : ℝ, lambda < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (patch n) f → WeightedHolderOn (patch n) (mu-1) gamma f →
      WeightedHolderOn (patch (n+1)) mu gamma (green f)
  remainder_gain : ∀ n < N, ∀ mu : ℝ, lambda < mu → mu < 1 → ∀ w : Correction,
    OrdinaryDomainData (patch n) lambda w →
      WeightedHolderOn (patch (n+1)) mu gamma (remainder (correctionValue w))

def fixedLocalMap {R : Correction} {lambda gamma : ℝ}
    {patch : ℕ → Set Point} {N : ℕ} (P : FixedOrdinaryCalculus R lambda gamma patch N)
    (n : ℕ) (hn : n < N) :
    LocalOrdinaryParametrix R lambda gamma (patch n) (patch (n+1)) where
  green := P.green
  remainder := P.remainder
  gamma_pos := P.gamma_pos
  gamma_le_one := P.gamma_le_one
  outer_height := P.height n hn.le
  inner_subset := P.nested n hn
  respects_halfSpace := P.respects_halfSpace
  left_identity := P.left_identity n hn
  gain := P.gain n hn
  remainder_gain := P.remainder_gain n hn

theorem fixed_maps {R : Correction} {lambda gamma : ℝ}
    {patch : ℕ → Set Point} {N : ℕ} (P : FixedOrdinaryCalculus R lambda gamma patch N)
    (n : ℕ) (hn : n < N) :
    (fixedLocalMap P n hn).green=P.green ∧ (fixedLocalMap P n hn).remainder=P.remainder := ⟨rfl,rfl⟩

theorem patch_subset_start {R : Correction} {lambda gamma : ℝ}
    {patch : ℕ → Set Point} {N : ℕ} (P : FixedOrdinaryCalculus R lambda gamma patch N)
    (n : ℕ) (hn : n ≤ N) : patch n ⊆ patch 0 := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact (P.nested n (by omega)).trans (ih (by omega))

/-- Finite iteration of the actual localized nonlinear equation, with the
same B,R,v and the same G,remainder throughout. Initial weighted Holder
entry, source/background estimates and each localized domain membership
remain explicit inputs. No intermediate improved estimate is assumed. -/
theorem actual_finite_iteration (B R v : Correction) (nu beta gamma : ℝ)
    (patch : ℕ → Set Point) (N : ℕ)
    (P : FixedOrdinaryCalculus R (-1+nu/2) gamma patch N)
    (c : ∀ i : Fin N, OrdinaryCutoff (patch i.val) (patch (i.val+1)) gamma)
    (hnu : 0 < nu) (hb : beta < 2) (hgap : 3/2+nu < beta)
    (hB : SmoothCorrection B) (hv : SmoothCorrection v)
    (he : EqOn (augmentedSource B v) 0 halfSpace)
    (hdomain : ∀ i : Fin N, OrdinaryDomainData (patch i.val) (-1+nu/2)
      (scalarMultiply (c i).chi v))
    (hsource : WeightedHolderOn (patch 0) (beta-2) gamma (augmentedSource B 0))
    (hbackground : WeightedHolderOn (patch 0) (beta-1) gamma (correctionValue (R-B)))
    (hstart : WeightedHolderOn (patch 0) (-1+nu) gamma (correctionValue v)) :
    ∀ n ≤ N, WeightedHolderOn (patch n) (weightAt nu n) gamma (correctionValue v) := by
  intro n hn
  induction n with
  | zero => simpa only [weight_zero nu (by linarith)] using hstart
  | succ n ih =>
    have hnN : n < N := by omega
    have hcurrent := ih (by omega : n ≤ N)
    have hwin := iteration_window nu beta hnu hb hgap (n+1)
    have hweights := source_weight_bounds nu beta (weightAt nu n) hnu hgap
      (weight_above_minus_one nu hnu n)
    rw [←weight_succ] at hweights
    exact actual_improvement B R v (-1+nu/2) gamma beta (weightAt nu n) (weightAt nu (n+1))
      (patch n) (patch (n+1)) (fixedLocalMap P n hnN) (c ⟨n,hnN⟩)
      hwin.2.1 hwin.2.2 hB hv he (hdomain ⟨n,hnN⟩)
      (weightedHolder_mono hsource (patch_subset_start P n hnN.le))
      (weightedHolder_mono hbackground (patch_subset_start P n hnN.le)) hcurrent
      hweights.1 hweights.2.1 hweights.2.2.1 hweights.2.2.2

theorem actual_half_order (B R v : Correction) (nu beta gamma : ℝ)
    (patch : ℕ → Set Point)
    (P : FixedOrdinaryCalculus R (-1+nu/2) gamma patch (capIndex nu))
    (c : ∀ i : Fin (capIndex nu), OrdinaryCutoff (patch i.val) (patch (i.val+1)) gamma)
    (hnu : 0 < nu) (hb : beta < 2) (hgap : 3/2+nu < beta)
    (hB : SmoothCorrection B) (hv : SmoothCorrection v)
    (he : EqOn (augmentedSource B v) 0 halfSpace)
    (hdomain : ∀ i : Fin (capIndex nu), OrdinaryDomainData (patch i.val) (-1+nu/2)
      (scalarMultiply (c i).chi v))
    (hsource : WeightedHolderOn (patch 0) (beta-2) gamma (augmentedSource B 0))
    (hbackground : WeightedHolderOn (patch 0) (beta-1) gamma (correctionValue (R-B)))
    (hstart : WeightedHolderOn (patch 0) (-1+nu) gamma (correctionValue v)) :
    WeightedHolderOn (patch (capIndex nu)) (1/2) gamma (correctionValue v) := by
  simpa only [weight_at_capIndex nu hnu] using
    actual_finite_iteration B R v nu beta gamma patch (capIndex nu) P c hnu hb hgap
      hB hv he hdomain hsource hbackground hstart (capIndex nu) le_rfl

end KWA3OrdinaryIteration
