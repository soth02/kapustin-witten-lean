import Input3PhysicalFluxBox
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 CubeOrthogonality1160
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3AllPeriodSeparation (Space finite_cell)
open Input3OriginalProjectors (band)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

theorem pt_x (y : ℝ) : Continuous (fun x : Space => pt x y) := by
  apply continuous_pi;intro i
  refine Fin.lastCases continuous_const (fun j => ?_) i
  simpa only [pt,Fin.snoc_castSucc] using continuous_apply j

theorem pt_y (x : Space) : Continuous (fun y : ℝ => pt x y) := by
  apply continuous_pi;intro i
  refine Fin.lastCases continuous_id (fun j => ?_) i
  simp only [pt,Fin.snoc_castSucc];exact continuous_const

theorem slice_horizontal {E : Type*} [TopologicalSpace E] {W : Point→E} (h : ContinuousOn W Slab) {y : ℝ}
    (hy : y∈band) : Continuous (fun x : Space => W (pt x y)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change ContinuousAt (W ∘ (fun z : Space => pt z y)) x
  exact ((h _ ((pt_slab x y).2 hy)).continuousAt (Slab_open.mem_nhds ((pt_slab x y).2 hy))).comp (f:=fun z : Space => pt z y) (pt_x y).continuousAt

theorem slice_integral_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) {W : Point→E} (h : ContinuousOn W Slab) {y : ℝ} (hy : y∈band) :
    ContinuousAt (fun t => ∫ x in Q (a k),W (pt x t)) y := by
  let s := y/2
  let t := (y+4)/2
  have hs : 0<s := half_pos hy.1
  have ht : t<4 := by dsimp only [t];linarith [hy.2]
  have loc : Ioo s t∈𝓝 y := Ioo_mem_nhds (by dsimp only [s];linarith [hy.1]) (by dsimp only [t];linarith [hy.2])
  have hin : Ioo s t⊆band := fun _ hm => ⟨hs.trans hm.1,hm.2.trans ht⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=low k s) (b:=high k t)).exists_bound_of_continuousOn (h.mono (box_slab hs ht))
  letI : IsFiniteMeasure (volume.restrict (Q (a k))) := ⟨by rw [Measure.restrict_apply_univ];exact finite_cell _⟩
  apply continuousAt_of_dominated (bound:=fun _ => B) _ _ (integrable_const _) _
  · filter_upwards [loc] with r hr using (slice_horizontal h (hin hr)).aestronglyMeasurable
  · filter_upwards [loc] with r hr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Q (a k))] with x hx
    apply hB
    refine ⟨fun i => Fin.lastCases hr.1.le (fun j => ?_) i,fun i => Fin.lastCases hr.2.le (fun j => ?_) i⟩
    · simpa only [low_front,pt,Fin.snoc_castSucc] using (hx j).1.le
    · simpa only [high_front,pt,Fin.snoc_castSucc] using (hx j).2.le
  · apply Eventually.of_forall
    intro x
    have hy' := (pt_slab x y).2 hy
    exact ((h _ hy').continuousAt (Slab_open.mem_nhds hy')).comp (pt_y x).continuousAt

end Input3EnergyDivergence
