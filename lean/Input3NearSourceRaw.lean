import Input3NearCutoff
import Input3NearPeriodize
open Set Filter KWTargetPerturbation KWA3HolderSpace KWA3OrdinaryParametrix KWMW268 KWMW272
open MWLitLprimeCLM775
open Input3OneSidedAction Input3OneSidedRaw Input3Shell Input3Period KWOneSided419
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3NearSource

noncomputable def source (cut : ℕ → Point → ℝ) (χ : Point → ℝ) (n : ℕ) (f : Source) : MSource 0 :=
  extS268 0 (KWReal196.cutR halfSpace χ (KWHalfA302.nearSrc cut n f))

noncomputable def packed (s : MSource 0) : Point → KWFmu370.St :=
  lift 0 (fun m => unpack.symm (s m))

theorem scaled_continuous {F : Source} {C : ℝ} (h : ScaledHolderBound Slab (1/3) C F) :
    ContinuousOn F Slab := by
  intro p hp
  apply tendsto_iff_dist_tendsto_zero.mpr
  let g := fun q : Point => C*(dist p q / p 3)^(1/3:ℝ)
  have hg : Continuous g := continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/3)).comp
    ((continuous_const.dist continuous_id).div_const _))
  have h0 : g p=0 := by simp [g,Real.zero_rpow (by norm_num : (1/3:ℝ)≠0)]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _ (h0 ▸ hg.continuousAt.continuousWithinAt : Tendsto g _ (nhds 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p (half_pos hp.1))] with q hq hd
  rw [dist_comm,dist_eq_norm]
  exact h.2 p hp q hq (by rw [dist_comm];exact le_of_lt hd)

theorem read_source {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    {χ : Point → ℝ} (hP : KWFinal233.P1 Qstar Ω)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (n : ℕ) (f : Source) (m : MPt 0) (h : chart 0 m ∈ halfSpace) :
    source (fun j => (c j).chi) χ n f m = (c n).chi (chart 0 m) • f (chart 0 m) := by
  classical
  change (if chart 0 m∈halfSpace then (1:ℝ) •
    KWReal196.cutR halfSpace χ (KWHalfA302.nearSrc (fun j => (c j).chi) n f) (chart 0 m) else 0)=_
  rw [if_pos h,one_smul,KWReal196.cutR_apply _ _ _ _ h]
  change χ _ • ((c n).chi _ • f _) = _
  by_cases hm : chart 0 m ∈ Ω n
  · rw [KWHalfA302.chi_one hP hU n hm,one_smul]
  · rw [(c n).supported _ h hm,zero_smul,smul_zero]

/-- The original 443 source at identity inner cutoff is a continuous periodic
packed forcing, with the full directed one-sided holder bound at source weight μ. -/
theorem admissible {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint} {χ : Point → ℝ}
    (hP : KWFinal233.P1 Qstar Ω)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (n : ℕ) (hc : KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : Ω n ⊆ Q0box 0)
    {μ : ℝ} {f : Source} (hf : WeightedHolderOn (Ω n) (μ-1) (1/3) f) :
    let F := packed (source (fun j => (c j).chi) χ n f)
    ContinuousOn F Slab ∧ KWGraph545.PeriodicInterior 0 F ∧ ChartBdd (normalized μ F) := by
  let s := source (fun j => (c j).chi) χ n f
  let pack : KWAlignedAugmentedSource.Value →L[ℝ] KWFmu370.St := unpack.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let H := fun p => (c n).chi p • normalizedField (μ-1) f p
  let G := fun p => (c n).chi p • f p
  obtain ⟨C,hC,hH⟩ := cutoff_global (c n) (hP n).1 hc.1 hc.2.1 hf
  have hcH : ContinuousOn H Slab := scaled_continuous hH
  have rec (p : Point) (hp : p∈Slab) : (p 3)^(μ-1) • H p = G p := by
    dsimp only [H,G];rw [smul_comm,normalizedField_recover _ f p hp.1]
  have hcG : ContinuousOn G Slab := by
    have hpw : ContinuousOn (fun p : Point => (p 3)^(μ-1)) Slab := by
      apply ContinuousOn.rpow_const (f:=fun q : Point => q 3) (continuous_apply (3:Fin 4)).continuousOn
      intro p hp;exact Or.inl hp.1.ne'
    exact (hpw.smul hcH).congr (fun p hp => (rec p hp).symm)
  have off (p : Point) (hp : p∈Slab) (h : p∉Q0box 0) : pack (G p)=0 := by
    dsimp only [G];rw [(c n).supported p hp.1 (fun h' => h (hb h')),zero_smul,map_zero]
  have hread (p : Point) (hp : p∈Slab) :
      packed s p = pack (G (KWSeam449.shift 0 (center p) p)) := by
    have hy : p 3∈Icc (0:ℝ) 4 := ⟨hp.1.le,hp.2.le⟩
    simp only [packed,lift,dif_pos hy]
    dsimp only [s]
    rw [read_source hP hU c n f _ (show chart 0 (proj 0 p hy)∈halfSpace by
      change 0<chart 0 _ 3;rw [chart_height];exact hp.1),chart_center]
    rfl
  have hcont : ContinuousOn (packed s) Slab :=
    (centered_continuous (pack.continuous.comp_continuousOn hcG) off).congr hread
  have hchart (p : Point) (hp : p∈Q0box 0) : packed s p=pack (G p) := by
    rw [hread p hp.2,←chart_center p (Q0box_y hp),KWMW268N.chart_proj 0 hp]
  have e (p : Point) (hp : p∈Q0box 0) : normalized μ (packed s) p=pack (H p) := by
    unfold normalized
    rw [hchart p hp,←map_smul,←map_smul]
    apply congrArg pack
    by_cases h : p∈Ω n
    · have hy := (hP n).1 p h
      have hval : ((weight μ p)⁻¹ * p 3)=(p 3)^(-(μ-1)) := by
        rw [weight,rS1_lo hy.2,←Real.rpow_neg hy.1.le]
        calc (p 3)^(-μ) * p 3 = (p 3)^(-μ)*(p 3)^(1:ℝ) := by rw [Real.rpow_one]
             _ = _ := by rw [←Real.rpow_add hy.1];congr 1;ring
      rw [smul_smul,hval]
      dsimp only [G,H,normalizedField];exact smul_comm _ _ _
    · have hv := (c n).supported p hp.2.1 h
      simp only [G,H,hv,zero_smul,smul_zero]
  refine ⟨hcont,lift_per 0 _,?_⟩
  apply bdd_of_rho (mul_nonneg (norm_nonneg pack) hC)
  refine ⟨fun p hp => ?_,fun p hp q hq hd => ?_⟩
  · rw [e p hp]
    exact (pack.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hH.1 p hp.2) (norm_nonneg _))
  · rw [e p hp,e q hq,←map_sub]
    exact (pack.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hH.2 p hp.2 q hq.2 hd) (norm_nonneg pack)).trans_eq (mul_assoc ..).symm)

end Input3NearSource
