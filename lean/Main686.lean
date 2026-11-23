import Leaves659
set_option autoImplicit false
set_option pp.fullNames true
open KWCoordinateLaplacian KWScalarEnd124
open scoped Topology

namespace KWHBarCont686

theorem l1a_cont : ∀ (a C : ℝ),
  ContinuousOn (fun q : Point => u2 q.1 q.2.1 q.2.2 +
    (C / rad q.1 q.2.1 q.2.2 - 3 * a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2))
    {p : Point | 0 < p.2.2 ∧ 0 < rad p.1 p.2.1 p.2.2} ∧
  ContinuousOn (fun q : Point => u2 q.1 q.2.1 q.2.2 -
    (C / rad q.1 q.2.1 q.2.2 - 3 * a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2))
    {p : Point | 0 < p.2.2 ∧ 0 < rad p.1 p.2.1 p.2.2} := by
  intro a C
  have hpoly : Continuous (fun q : Point =>
      q.2.2 * (q.1 ^ 2 + q.2.1 ^ 2) + 4 * q.2.2 ^ 3 / 3) := by
    fun_prop
  have hrad : Continuous (fun q : Point => rad q.1 q.2.1 q.2.2) := by
    unfold rad
    fun_prop
  have hu : ContinuousOn (fun q : Point => u2 q.1 q.2.1 q.2.2)
      {p : Point | 0 < p.2.2 ∧ 0 < rad p.1 p.2.1 p.2.2} := by
    intro p hp
    have hy := hp.1
    have hpos : 0 < p.2.2 * (p.1 ^ 2 + p.2.1 ^ 2) + 4 * p.2.2 ^ 3 / 3 := by
      positivity
    exact (hpoly.continuousAt.log (ne_of_gt hpos)).continuousWithinAt
  have hg : ContinuousOn (fun q : Point =>
      C / rad q.1 q.2.1 q.2.2 - 3 * a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2)
      {p : Point | 0 < p.2.2 ∧ 0 < rad p.1 p.2.1 p.2.2} := by
    intro p hp
    have hr : rad p.1 p.2.1 p.2.2 ≠ 0 := ne_of_gt hp.2
    exact ((continuousAt_const.div hrad.continuousAt hr).sub
      (continuousAt_const.div (hrad.continuousAt.pow 2) (pow_ne_zero 2 hr))).continuousWithinAt
  exact ⟨hu.add hg, hu.sub hg⟩

end KWHBarCont686
