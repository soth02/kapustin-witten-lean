import Input3NearSourceRaw
import Input3WeightedSectionCompatibility
open scoped Classical
open Set KWTargetPerturbation KWA3HolderSpace KWA3OrdinaryParametrix KWMW268 KWMW272
open Input3OneSidedAction Input3OneSidedRaw Input3Shell Input3Period
open Input3FiniteForcing (fieldSlots)
open KWGraph545 KWXprimeU1 KWFmu370 Input3WeightedUniqueness
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
set_option autoImplicit false
noncomputable section
namespace Input3NearSource

theorem masked_source {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint} {χ : Point → ℝ}
    (hP : KWFinal233.P1 Qstar Ω)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (n : ℕ) (hb : Ω n ⊆ Q0box 0) (f : Source) (m : MPt 0) :
    let s := source (fun j => (c j).chi) χ n f
    s m = if chart 0 m∈Q0box 0 then unpack (packed s (chart 0 m)) else 0 := by
  classical
  dsimp only
  by_cases h : chart 0 m∈Q0box 0
  · rw [if_pos h]
    unfold packed lift
    rw [dif_pos (Q0box_y h),proj_chart,LinearEquiv.apply_symm_apply]
  · rw [if_neg h]
    by_cases hh : chart 0 m∈halfSpace
    · rw [read_source hP hU c n f m hh,(c n).supported _ hh (fun w => h (hb w)),zero_smul]
    · change (if chart 0 m∈halfSpace then (1:ℝ) • _ else 0) = 0
      rw [if_neg hh]

/-- All original supported 443 near data receive the physical solution with its
weight-independent choice of five actual integral rows and its uniqueness
against every admissible weighted periodic classical solution. -/
theorem near_solution {nu : ℝ} (hnu : 0<nu) {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    {χ : Point → ℝ} (hP : KWFinal233.P1 Qstar Ω)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (n : ℕ) (hc : KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : Ω n ⊆ Q0box 0)
    {μ : ℝ} (hμ : -1+nu/2<μ) (h1 : μ<1) {f : Source} (hf : WeightedHolderOn (Ω n) (μ-1) (1/3) f) :
    let F := packed (source (fun j => (c j).chi) χ n f)
    ∃ U : Point → St, ContDiffOn ℝ 1 U Slab ∧ PeriodicInterior 0 U ∧ TraceBC U ∧
      EqOn (lphysSlab U) F Slab ∧
      (∀ i : Fin 5, EqOn (rawRow i F) (fieldSlots U i) (Q0box 0) ∧
        ChartBdd (fun p => (weight μ p)⁻¹ • fieldSlots U i p)) ∧
      ∀ ν : ℝ, -1<ν → ∀ V : Point→St, ContDiffOn ℝ 1 V Slab → PeriodicInterior 0 V →
        TraceBC V → Growth 0 ν V → EqOn (lphysSlab V) F (Q0box 0) → EqOn V U Slab := by
  obtain ⟨_,_,H⟩ := unique_physical_solution (show -1<μ by linarith) h1
  obtain ⟨hF,pF,bF⟩ := admissible hP hU c n hc hb hf
  obtain ⟨U,hU',pU,tU,eU,slots,hu⟩ := H _ hF pF bF
  exact ⟨U,hU',pU,tU,eU,fun i => ⟨(slots i).1,(slots i).2.1⟩,hu⟩

end Input3NearSource
