import Input3RawBottomTruncation
import Input3WeightedSlabCompactness
open MWLitCpackElaboration1201 KWTargetPerturbation KWXprimeU1 KWFmu370 KWOneSided419 KWFprime255 MWLitLprimeCLM775
open Input3PhysicalKernel Input3SourceCutoffs Input3Shell Input3OneSidedAction Input3FiniteForcing MeasureTheory Set Filter
open Input3OriginalProjectors (Q)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

theorem normalized_cont {μ : ℝ} {f : Point → St} (hc : ContinuousOn f KWMW272.Slab) :
    ContinuousOn (normalized μ f) KWMW272.Slab :=
  ((continuous_weight μ).inv₀ (fun _ hq => (weight_pos μ hq).ne')).smul ((continuous_apply (3:Fin 4)).continuousOn.smul hc)

theorem normalized_periodic (μ : ℝ) {f : Point → St} (hp : KWGraph545.PeriodicInterior 0 f) :
    KWGraph545.PeriodicInterior 0 (normalized μ f) := by
  apply norm_field_periodic
  intro p hs j
  have hn : (3:Fin 4) ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
  simp only [Pi.add_apply,Pi.single_eq_of_ne hn,add_zero,hp p hs j]

theorem cut_periodic (n : ℕ) {f : Point → St} (hp : KWGraph545.PeriodicInterior 0 f) :
    KWGraph545.PeriodicInterior 0 (cutoff n f) := by
  intro p hs j
  have hn : (3:Fin 4) ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
  simp only [cutoff,Pi.add_apply,Pi.single_eq_of_ne hn,add_zero,hp p hs j]

theorem raw_limit {μ : ℝ} (hm : -1<μ) (hm' : μ<1) (i : Fin 5) (f : Point → St)
    (hc : ContinuousOn f KWMW272.Slab) (hPer : KWGraph545.PeriodicInterior 0 f)
    (hb : ChartBdd (normalized μ f)) {p : Point} (hp : p∈Q) :
    Tendsto (fun n => rawRow i (cutoff n f) p) atTop (nhds (rawRow i f p)) := by
  obtain ⟨M,hM⟩ := cut_norms hb
  let F := fun n p => Cpack1201 (normalized μ (cutoff n f) p)
  let H := fun p => Cpack1201 (normalized μ f p)
  have hc' (n : ℕ) : ContinuousOn (cutoff n f) KWMW272.Slab :=
    ((gate_smooth n).continuous.comp (continuous_apply (3:Fin 4))).continuousOn.smul hc
  have hF (n : ℕ) : ChartBdd (F n) := bdd_of_rho (mul_nonneg (norm_nonneg _) (bounds (hM n).1).1)
    (rho_clm Cpack1201 (bounds (hM n).1).2)
  have H0 (n : ℕ) : NN (F n)≤‖Cpack1201‖*M := (NN_clm_le Cpack1201 (hM n).1).trans
    (mul_le_mul_of_nonneg_left (hM n).2.1 (norm_nonneg _))
  have hpt (q : Point) (hq : q∈Q) : Tendsto (fun n => F n q) atTop (nhds (H q)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [gate_evt (q 3) hq.2.1] with n hn
    simp only [F,H,normalized_cut,hn,one_smul]
  have he := action_limit hm hm' i F H
    (fun n => Cpack1201.continuous.comp_continuousOn (normalized_cont (hc' n)))
    (fun n q hq j => congrArg Cpack1201 (normalized_periodic μ (cut_periodic n hPer) q hq j)) hF H0 hpt hp
  rw [←show action i (weightedField μ H) p=rawRow i f p from action_congr (represents μ f) i hp.2]
  exact he.congr (fun n => action_congr (represents μ (cutoff n f)) i hp.2)

/-- A genuine periodic C¹ slab solution for raw forcing at all indicial weights.
The values and the four actual scaled first derivatives agree with the same explicit
physical action at every point of the original period-six chart. -/
theorem solution {μ : ℝ} (hm : -1<μ) (hm' : μ<1) (f : Point → St)
    (hc : ContinuousOn f KWMW272.Slab) (hPer : KWGraph545.PeriodicInterior 0 f)
    (hb : ChartBdd (normalized μ f)) :
    ∃ U : Point → St, ContDiffOn ℝ 1 U KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 U ∧ TraceBC U ∧
      (∀ (i : Fin 5) (p : Point), p∈Q → rawRow i f p=fieldSlots U i p) ∧
      ∀ p∈Q, readout p (fun i => fieldSlots U i p)=f p := by
  obtain ⟨M,hM⟩ := cut_norms hb
  have hc' (n : ℕ) : ContinuousOn (cutoff n f) KWMW272.Slab :=
    ((gate_smooth n).continuous.comp (continuous_apply (3:Fin 4))).continuousOn.smul hc
  choose u hu hP hT hslots heq using fun n => base_field (cutoff n f) (hc' n) (cut_periodic n hPer) (hM n).2.2
  obtain ⟨B,hB,H⟩ := raw_c5 hm hm'
  have m0 := (bounds (hM 0).1).1.trans (hM 0).2.1
  have hslotsB (n : ℕ) (i : Fin 5) : RhoBound (B*M) (fun p => (weight μ p)⁻¹ • fieldSlots (u n) i p) := by
    have H' := (H i _ (normalized_cont (hc' n)) (normalized_periodic μ (cut_periodic n hPer)) (hM n).1).2
    have hR := MWLitXprimeUniformSlotLimit755.rho_of_NN_le (mul_nonneg hB m0) H'.1
      (H'.2.trans (mul_le_mul_of_nonneg_left (hM n).2.1 hB))
    exact KWXprimeU1.RhoBound_congr (fun p hp => congrArg ((weight μ p)⁻¹ • ·) (hslots n i p hp)) hR
  obtain ⟨σ,hσ,U,hU,hUP,hUT,hl⟩ := slab_weighted_limit μ u _ (mul_nonneg hB m0) hu hP hT hslotsB
  refine ⟨U,hU,hUP,hUT,?_,?_⟩
  · intro i p hp
    exact tendsto_nhds_unique ((raw_limit hm hm' i f hc hPer hb hp).comp hσ.tendsto_atTop)
      ((hl i p hp.2).congr (fun n => (hslots (σ n) i p hp).symm))
  · intro p hp
    have hlim := (continuous_readout p).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun i => hl i p hp.2))
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [hσ.tendsto_atTop.eventually (gate_evt (p 3) hp.2.1)] with n hn
    change f p=readout p (fun i => fieldSlots (u (σ n)) i p)
    rw [heq (σ n) p hp,cutoff,hn,one_smul]

end Input3OneSidedRaw