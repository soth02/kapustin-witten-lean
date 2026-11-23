import Input3AllPeriodWeightedNearSolution
import Input3SmoothCutoffProfile
import Input3WeightedPhysicalPreimage
import Input3SameSourceSection
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWA3HolderSpace KWA3OrdinaryParametrix
open Input3Period KWOneSided419 KWCut443 KWL0321
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3WeightedDilation

/-- An unconditional particular preimage for every near datum in 443 with a
single fixed smooth scalar profile. The full raw equality includes seams and faces. -/
theorem near_preimage {k : ℕ} {ν μ : ℝ} (hν : 0<ν) (hμ : -1+ν/2<μ) (h1 : μ<1)
    {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint} {χ : Point→ℝ}
    (hP : KWFinal233.P1 Qstar Ω) (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (hc : ∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi)
    (g : ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (h0 : g 0=0) (h1g : g 1=1)
    (n : ℕ) (hb : Ω n⊆Q0box k) {f : Source} (hf : WeightedHolderOn (Ω n) (μ-1) (1/3) f) :
    ∃ z∈XlamS1 k (-1+ν/2),
      PhysLm0 k z=extS268 k (KWReal196.cutR halfSpace χ (KWHalfA302.nearSrc (fun j p => g ((c j).chi p)) n f)) ∧
      z∈HmuS1cut k μ := by
  let d := fun j => reshape (c j) (hP j).1 (hc j) g hg h0 h1g
  have e (j : ℕ) : (d j).chi=g ∘ (c j).chi := rfl
  have hP3 : KWHremLocal363.CutoffP3 Qstar (d n).chi := e n ▸ compose_P3 (hc n) g hg h0
  obtain ⟨U,hR,hper,hS,_,hs⟩ := near_solution hν hμ h1 hP hU d n hP3 hb hf
  exact Input3WeightedRawDescent.source_preimage hR hper hS hμ hs

/-- The literal 443 gain for the same previously selected raw map, across all
weights and forcings. The sole analytic premise at this stage is CutReg. -/
theorem near_gain {k N : ℕ} {ν : ℝ} (hν : 0<ν) {Ω : ℕ → Set Point}
    {Qstar : Set KWTargetApproximation.BoundaryPoint} {χ : Point→ℝ}
    (hP : KWFinal233.P1 Qstar Ω) (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (hc : ∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi)
    (g : ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (h0 : g 0=0) (h1g : g 1=1)
    (hb : ∀ n<N, Ω n⊆Q0box k) {G : MSource k →ₗ[ℝ] MState k}
    (hMW : MWClause1 k G (-1+ν/2)) (hreg : CutReg k (-1+ν/2)) :
    NearGainCut k (PhysLm0 k) G (fun n p => g ((c n).chi p)) χ (-1+ν/2) Ω N := by
  intro n hn μ hμ h1 f _ hf
  obtain ⟨z,hz,he,hc'⟩ := near_preimage hν hμ h1 hP hU c hc g hg h0 h1g n (hb n hn) hf
  exact Input3SameSource.selected_cut hMW hreg hμ h1 hz he hc'

end Input3WeightedDilation
