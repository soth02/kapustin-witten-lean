import Input3IsotropicPhysicalDilation
import Input3NearSourceRaw
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWA3HolderSpace
open Input3Period KWGraph545
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3WeightedDilation

/-- Extending the height window of the estimate costs nothing for data supported
through height one. Any normalized test pair crossing height four is zero at both ends. -/
theorem half_bound {E : Type*} [NormedAddCommGroup E] {H : Point→E} {C : ℝ}
    (hC : 0≤C) (h : ScaledHolderBound Slab (1/3) C H) (hz : ∀ p : Point, 1<p 3 → H p=0) :
    ScaledHolderBound halfSpace (1/3) C H := by
  constructor
  · intro p hp
    by_cases hy : p 3<4
    · exact h.1 p ⟨hp,hy⟩
    · rw [hz p (by linarith)];simpa using hC
  · intro p hp q hq hd
    have hh := dist_le_pi_dist p q 3
    rw [Real.dist_eq] at hh
    have he := abs_le.mp hh
    by_cases hh0 : p 3<4 ∧ q 3<4
    · exact h.2 _ ⟨hp,hh0.1⟩ _ ⟨hq,hh0.2⟩ hd
    · have z1 : 1<p 3 := by by_contra! H;exact hh0 ⟨by linarith,by linarith [he.1]⟩
      have z2 : 1<q 3 := by by_contra! H;exact hh0 ⟨by linarith [he.2],by linarith⟩
      rw [hz p z1,hz q z2,sub_zero,norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg dist_nonneg (show 0<p 3 from hp).le) _)

theorem compressed_bound {E : Type*} [NormedAddCommGroup E] {H : Point→E} {C t : ℝ}
    (ht : 0<t) (h : ScaledHolderBound halfSpace (1/3) C H) :
    ScaledHolderBound Slab (1/3) C (fun p => H (t • p)) := by
  have hs {p : Point} (hp : p∈Slab) : t • p∈halfSpace := mul_pos ht hp.1
  refine ⟨fun p hp => h.1 _ (hs hp),?_⟩
  intro p hp q hq hd
  have hd' : dist (t • p) (t • q)≤(t • p) 3/2 := by
    rw [scale_dist ht.le,scale_height];nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hd)]
  simpa only [scale_dist ht.le,scale_height,mul_div_mul_left _ _ ht.ne'] using h.2 _ (hs hp) _ (hs hq) hd'

/-- Genuine period-six source formed by reading the centered representative.
Tangential seams carry zero when the source vanishes on the entire box exterior. -/
noncomputable def baseCopy (H : Point→St) (p : Point) : St := lift 0 (fun m => H (chart 0 m)) p

theorem base_read (H : Point→St) {p : Point} (hp : p∈Q0box 0) : baseCopy H p=H p := by
  simp only [baseCopy,lift,dif_pos (Q0box_y hp),KWMW268N.chart_proj 0 hp]

theorem base_periodic (H : Point→St) : PeriodicInterior 0 (baseCopy H) := lift_per 0 _

theorem base_cont {H : Point→St} (hc : ContinuousOn H Slab) (hz : ∀ p∈Slab, p∉Q0box 0 → H p=0) :
    ContinuousOn (baseCopy H) Slab := by
  apply (Input3NearSource.centered_continuous hc hz).congr
  intro p hp
  have hy : p 3∈Icc (0:ℝ) 4 := ⟨hp.1.le,hp.2.le⟩
  simp only [baseCopy,lift,dif_pos hy,Input3NearSource.chart_center]

theorem holder_cont {H : Point→St} {C : ℝ} (h : ScaledHolderBound Slab (1/3) C H) : ContinuousOn H Slab := by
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

end Input3WeightedDilation
