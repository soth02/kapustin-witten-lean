import Input3OriginalFiniteForcing
import BoxSlab265

open KWTargetPerturbation Set Filter
open Input3OriginalProjectors (Q band)
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3FiniteChart (Space)
open KWFmu370 (St)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PeriodicHolder

def ClosedCell (p : Point) := p ∈ KWMW272.Slab ∧ ∀ j : Fin 3, |p j.castSucc| ≤ 3

noncomputable def shrink (a : ℝ) (p : Point) : Point := pt (fun j => a*p j.castSucc) (p 3)

theorem shrink_cont (p : Point) : Continuous (fun a => shrink a p) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Continuous (fun _ : ℝ => p 3)
    exact continuous_const
  · simp only [shrink,pt,Fin.snoc_castSucc]
    exact continuous_id.mul continuous_const

theorem shrink_one (p : Point) : shrink 1 p = p := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact pt_height _ _
  · simp [shrink,pt,Fin.snoc_castSucc]

theorem shrink_in {p : Point} (hp : ClosedCell p) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : shrink a p ∈ Q := by
  apply Input3FiniteChart.chart_pt hp.1
  intro j
  change -3<a*p j.castSucc ∧ a*p j.castSucc<3
  apply abs_lt.mp
  rw [abs_mul,abs_of_pos ha.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hp.2 j) ha.1.le) (by linarith [ha.2])

theorem shrink_dist (p q : Point) {a : ℝ} (ha : |a|≤1) :
    dist (shrink a p) (shrink a q) ≤ dist p q := by
  apply (dist_pi_le_iff (dist_nonneg ..)).mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact dist_le_pi_dist p q 3
  · simp only [shrink,pt,Fin.snoc_castSucc]
    rw [Real.dist_eq]
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ((one_mul _).le.trans (dist_le_pi_dist p q _))

theorem closed_increment {U : Point → St} (hc : ContinuousOn U KWMW272.Slab) {C : ℝ} (hC : 0≤C)
    (h : KWFprime255.RhoBound C U) {p q : Point} (hp : ClosedCell p) (hq : ClosedCell q)
    (hd : dist p q ≤ p 3 / 2) : ‖U p-U q‖ ≤ C * (dist p q / p 3)^(1/3:ℝ) := by
  have tend (z : Point) (hz : ClosedCell z) : Tendsto (fun a => U (shrink a z)) (𝓝[<] 1) (𝓝 (U z)) := by
    have ht : Tendsto (fun a => shrink a z) (𝓝[<] 1) (𝓝 z) := by
      simpa only [shrink_one] using ((shrink_cont z).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    exact ((hc.continuousAt (KWMW272.Slab_open.mem_nhds hz.1)).tendsto).comp ht
  apply le_of_tendsto ((tend p hp).sub (tend q hq)).norm
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with a ha
  have hl := shrink_dist p q (a := a) (by rw [abs_of_pos ha.1]; exact ha.2.le)
  have hh := h.2 _ (shrink_in hp ha) _ (shrink_in hq ha) (show dist (shrink a p) (shrink a q)≤p 3/2 from hl.trans hd)
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (dist_nonneg ..) hp.1.1.le)
    (div_le_div_of_nonneg_right hl hp.1.1.le) (by norm_num)) hC)

end Input3PeriodicHolder
