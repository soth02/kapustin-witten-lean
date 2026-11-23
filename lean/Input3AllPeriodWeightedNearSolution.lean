import Input3WeightedSourceRescaling
import Input3AllPeriodNearDatum
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWA3HolderSpace
open Input3Period KWGraph545 KWA3OrdinaryParametrix
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open Input3FiniteForcing (fieldSlots)
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Input3WeightedDilation

/-- For the whole indicial interval and every period, a lower-collar source
has a genuine physical preimage with all five normalized Cartesian slots. -/
theorem collar_solution {k : ℕ} {μ : ℝ} (hμ : -1<μ) (h1 : μ<1) (H : Point→St)
    (hb : ∃ C : ℝ, 0≤C ∧ ScaledHolderBound halfSpace (1/3) C H)
    (hoff : ∀ p∈halfSpace, p∉Q0box k → H p=0) (hz : ∀ p : Point, 1<p 3 → H p=0) :
    ∃ U : Point→St, ContDiffOn ℝ 1 U Slab ∧ PeriodicInterior k U ∧
      EqOn (lphysSlab U) (fun p => (p 3)^(μ-1) • H p) (Q0box k) ∧
      ∀ i : Fin 5, ∃ C : ℝ, 0≤C ∧ RhoBound k C (fun p => (p 3)^(-μ) • fieldSlots U i p) := by
  obtain ⟨C,hC,h⟩ := hb
  obtain ⟨hc,hper,hn⟩ := base_admissible (μ:=μ) hC h hoff
  obtain ⟨_,_,solve⟩ := Input3OneSidedRaw.physical_solution hμ h1
  obtain ⟨V,hs,hp,_,hF,hS⟩ := solve _ hc hper hn
  refine ⟨fun q => V (scale k • q),hs.comp (contDiffOn_const.smul contDiffOn_id) (scale_slab k),
    scale_periodic k hp,?_,fun i => rescaled_slot hs i (hS i).2.1⟩
  intro p hq
  have hx := scale_slab k hq.2
  have hd := (hs.contDiffAt (Slab_open.mem_nhds hx)).differentiableAt (by norm_num)
  exact (physical_homothety (scale_pos k) hq.2.1 hd).trans
    ((congrArg (fun z : St => scale k • z) (hF hx)).trans (forcing_read μ H hz hq))

/-- Every original near datum has a periodic C¹ physical preimage in the
specified weight on every box. The scalar cutoff and extension are the original
station data, including the raw mask on seams and faces. -/
theorem near_solution {k : ℕ} {ν μ : ℝ} (hν : 0<ν) (hμ : -1+ν/2<μ) (h1 : μ<1)
    {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint} {χ : Point→ℝ}
    (hP : KWFinal233.P1 Qstar Ω) (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (n : ℕ) (hc : KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : Ω n⊆Q0box k)
    {f : Source} (hf : WeightedHolderOn (Ω n) (μ-1) (1/3) f) :
    ∃ U : Point→St, ContDiffOn ℝ 1 U Slab ∧ PeriodicInterior k U ∧
      (∀ i : Fin 5, ∃ C : ℝ, 0≤C ∧ RhoBound k C (fun p => (p 3)^(-μ) • fieldSlots U i p)) ∧
      EqOn (lphysSlab U) (nearField (c n).chi f) (Q0box k) ∧
      ∀ m : MPt k, originalNear k (fun j => (c j).chi) χ n f m =
        if chart k m∈Q0box k then unpack (lphysSlab U (chart k m)) else 0 := by
  obtain ⟨H,hO,hZ⟩ := near_normalized (c n) (hP n).1 hc hb hf
  obtain ⟨U,hR,hP',he,hs⟩ := collar_solution (by linarith : -1<μ) h1 _ H hO hZ
  have e : EqOn (lphysSlab U) (nearField (c n).chi f) (Q0box k) :=
    fun p hp => (he hp).trans (near_recover μ _ f hp.2.1)
  refine ⟨U,hR,hP',hs,e,fun m => ?_⟩
  rw [near_mask hP hU c n hb]
  split_ifs with hh
  · rw [e hh]
  · rfl

end Input3WeightedDilation
