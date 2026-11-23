import Joint165

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PoissonInterior165

theorem closed_local_interior (x0 x : E) (hx0 : ‖x0‖ < 1)
    (hx : x ∈ Metric.closedBall x0 ((1 - ‖x0‖) / 2)) : ‖x‖ < 1 := by
  have hdist : ‖x - x0‖ ≤ (1 - ‖x0‖) / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hnorm := norm_sub_norm_le x x0
  linarith

theorem local_compact_bound {V : Type*} [NormedAddCommGroup V]
    (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x0 : E) (hx0 : ‖x0‖ < 1) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall x0 ((1 - ‖x0‖) / 2),
      ∀ w : PoissonC161.S, ‖f x w‖ ≤ C := by
  have hc : ContinuousOn (fun p : E × PoissonC161.S => f p.1 p.2)
      (Metric.closedBall x0 ((1 - ‖x0‖) / 2) ×ˢ Set.univ) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hm : ContinuousAt (fun q : E × PoissonC161.S =>
        (q.1, (q.2 : E))) p :=
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact ContinuousAt.comp (f := fun q : E × PoissonC161.S => (q.1, (q.2 : E)))
      (g := fun q : E × E => f q.1 q.2)
      (hf p.1 p.2 (interior_ne_sphere p.1
        (closed_local_interior x0 p.1 hx0 hp.1) p.2)) hm
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x0 ((1 - ‖x0‖) / 2)).prod
    (isCompact_univ : IsCompact (Set.univ : Set PoissonC161.S))).exists_bound_of_continuousOn hc
  exact ⟨C, fun x hx w => hC (x, w) ⟨hx, Set.mem_univ w⟩⟩

theorem kernel_jet_bounds (x0 : E) (hx0 : ‖x0‖ < 1) :
    ∃ C0 C1 C2 : ℝ,
      (∀ x ∈ Metric.closedBall x0 ((1 - ‖x0‖) / 2), ∀ w : PoissonC161.S,
        ‖kernel x w‖ ≤ C0) ∧
      (∀ x ∈ Metric.closedBall x0 ((1 - ‖x0‖) / 2), ∀ w : PoissonC161.S,
        ‖jet1 x w‖ ≤ C1) ∧
      (∀ x ∈ Metric.closedBall x0 ((1 - ‖x0‖) / 2), ∀ w : PoissonC161.S,
        ‖jet2 x w‖ ≤ C2) := by
  obtain ⟨C0, h0⟩ := local_compact_bound kernel
    (fun x w h => (kernel_joint_smooth x w h 2).continuousAt) x0 hx0
  obtain ⟨C1, h1⟩ := local_compact_bound jet1
    (fun x w h => (jet1_joint_smooth x w h).continuousAt) x0 hx0
  obtain ⟨C2, h2⟩ := local_compact_bound jet2 jet2_joint_continuous x0 hx0
  exact ⟨C0, C1, C2, h0, h1, h2⟩

end PoissonInterior165
