import Input3OneSidedRawForcing
import Input3WeightedActionLimit
import Input3PositiveApproximation
import Input3OriginalSlabInverse
open KWTargetPerturbation KWXprimeU1 KWFprime255 MWLitLprimeCLM775 MeasureTheory Set Filter
open Input3PhysicalKernel Input3SourceCutoffs Input3Shell Input3OneSidedAction Input3FiniteForcing Input3ImageData
open Input3OriginalProjectors (Q)
open Input3ModeCommutation (Fchart)
open MWLitXprimeUniformSlotLimit755 (slots)
open MWLitCpackElaboration1201
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

/-- Every continuous periodic raw forcing already represented in Fprime has its
actual solution slots given by the physical 920 action, including non-polynomial data. -/
theorem base_solution (g : Fprime) (F : Point → KWFmu370.St) (hg : EqOn F (Fchart g) Q) :
    ∃ u : Xprime, Lprime u=g ∧ ∀ (i : Fin 5) (p : Point), p∈Q → rawRow i F p=slots u i p := by
  obtain ⟨A,hA⟩ := Input3OriginalSlabInverse.uniform_finite_bound
  obtain ⟨a,ha,haPt⟩ := Input3PositiveApprox.original_approximation g
  choose u hu using fun n => (finite_solve_bound A hA.2 (a n) (ha n).1).exists
  have hN (n : ℕ) : ‖u n‖≤A*(8*‖g‖) := (hu n).2.2.trans (mul_le_mul_of_nonneg_left (ha n).2 hA.1)
  choose G hc hper he hgc hgp hgb hgn using fun n => Input3ImageNorm.actual_inputs (a n)
  have hB (n : ℕ) : NN (weighted (G n))≤‖Cpack1201‖*(8*‖g‖) :=
    (hgn n).trans (mul_le_mul_of_nonneg_left (ha n).2 (norm_nonneg _))
  obtain ⟨P,_,hP,_,_,_⟩ := Input3ModeCommutation.exists_commuting_projectors
  have hslot (n : ℕ) (i : Fin 5) (p : Point) (hp : p∈Q) :
      action i (weighted (G n)) p=slots (u n) i p := by
    have him : ImageEq (G n) (u n) := by
      unfold ImageEq
      change EqOn (G n) (Fchart (Lprime (u n))) Q
      rw [(hu n).1];exact he n
    have h := Input3ImageNorm.finite_x_image P hP (u n) (hu n).2.1 _ (hc n) (hper n) him p hp
    exact Fin.cases h.1 h.2 i
  have hPt (p : Point) (hp : p∈Q) : Tendsto (fun n => weighted (G n) p) atTop (nhds (weighted F p)) := by
    have hlim : Tendsto (fun n => G n p) atTop (nhds (F p)) := by
      rw [hg hp]
      exact (haPt p hp).congr (fun n => (he n hp).symm)
    exact Cpack1201.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.smul hlim)
  obtain ⟨σ,hσ,U,hU,hPer,hTr,hL⟩ := slab_limit u _ hN
  obtain ⟨v,hev,_⟩ := member_from_limit (fun n => u (σ n)) _ (fun n => hN (σ n)) U hU hPer hTr hL
  have hslotL (i : Fin 5) (p : Point) (hp : p∈Q) :
      Tendsto (fun n => slots (u (σ n)) i p) atTop (nhds (slots v i p)) := by
    rw [←fieldSlots_chart v hev i hp];exact hL i p hp
  have hfL (p : Point) (hp : p∈Q) : Tendsto (fun n => Fchart (Lprime (u (σ n))) p) atTop (nhds (Fchart g p)) := by
    simpa only [fun n => (hu n).1] using (haPt p hp).comp hσ.tendsto_atTop
  refine ⟨v,equation_from_limit _ v g hslotL hfL,?_⟩
  intro i p hp
  have hfull := action_limit (μ:=0) (by norm_num) (by norm_num) i (fun n => weighted (G n)) (weighted F)
    hgc hgp hgb hB hPt hp
  have hw (V : Point → KWFmu370.St) : weightedField 0 V=V := by
    funext q;simp [weightedField,weight]
  simp only [hw] at hfull
  exact tendsto_nhds_unique (hfull.comp hσ.tendsto_atTop) ((hslotL i p hp).congr (fun n => (hslot (σ n) i p hp).symm))

theorem base_field (F : Point → KWFmu370.St) (hc : ContinuousOn F KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 F) (hb : ChartBdd (fun p => p 3 • F p)) :
    ∃ U : Point → KWFmu370.St, ContDiffOn ℝ 1 U KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 U ∧ TraceBC U ∧
      (∀ (i : Fin 5) (p : Point), p∈Q → rawRow i F p=fieldSlots U i p) ∧
      ∀ p∈Q, readout p (fun i => fieldSlots U i p)=F p := by
  have hB : ∃ C, 0≤C ∧ RhoBound C (fun p => p 3 • F p) := ⟨_,bounds hb⟩
  let g := Input3ForcingField.fprimeOfField F hc hP hB
  have he : EqOn (Fchart g) F Q := Input3ForcingField.fprimeOfField_chart F hc hP hB
  obtain ⟨u,hu,hslots⟩ := base_solution g F he.symm
  obtain ⟨U,hU,hP',heU,hTr,_⟩ := witness_data u ‖u‖ le_rfl
  refine ⟨U,hU,hP',hTr,fun i p hp => (hslots i p hp).trans (fieldSlots_chart u heU i hp).symm,?_⟩
  intro p hp
  simp_rw [fun i => fieldSlots_chart u heU i hp]
  rw [←original_readout u hp,hu]
  exact he hp

end Input3OneSidedRaw