import KWPoissonGradientConvergence
import KWBoxGradientTransport

noncomputable section
open Filter Set Metric KWCoordinateLaplacian KWRLap453 KWPoisson KWBoxLinear
open scoped ContDiff Topology
namespace KWInteriorRegularity

theorem c1_near {q : Point} {R : ℝ} (hR : 0 < R) {u g : Point → ℝ}
    (h : Approximates q R u g) : ContDiffAt ℝ 1 u q :=
  (c1_of_approximation KWBoxGradientTransport.inner_estimate hR h).contDiffAt
    (ball_mem_nhds q (half_pos hR))

/-- Continuous forcing gives one continuous interior derivative of the constructed
zero-boundary inverse on each nondegenerate box. -/
theorem inverse_c1 {n : ℕ} (hn : 0 < n) (f : Field n) : Reg 1 (inverse hn f) := by
  intro q hq
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq)
  let r := R/2
  have hr : 0 < r := half_pos hR
  have sub : closedBall q r ⊆ interior (domain n) := (closedBall_subset_ball (half_lt_self hR)).trans hB
  apply ContDiffAt.contDiffWithinAt
  apply c1_near hr (g := fun p => -lift f p)
  let a := trial hn f
  refine ⟨fun k => (a k).val,fun k => (a k).solves.1,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (inverse_limit hn f) ε he] with k hk p hp
    let x : domain n := ⟨p,interior_subset (sub hp)⟩
    rw [lift_mem _ x.property,dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := value (a k)) (g := inverse hn f) x).trans_lt hk
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [local_forcing hn f (isCompact_closedBall q r) sub (half_pos he)] with k hk p hp
    have h := hk p hp
    let x : domain n := ⟨p,interior_subset (sub hp)⟩
    rw [lift_mem _ x.property,lift_mem _ x.property] at h
    rw [lift_mem _ x.property,show classicalLap (a k).val p = -(a k).force x by linarith [(a k).solves.2.2 x]]
    rw [dist_neg_neg,dist_comm]
    exact h.trans_lt (half_lt_self he)

end KWInteriorRegularity
