import First682
set_option autoImplicit false
noncomputable section
namespace KWHBar682
open KWCoordinateLaplacian KWScalarEnd124
open Filter Set
open scoped Topology

/-- Only the barrier is continuous. No continuity premise on the scalar is needed. -/
theorem sphere_core (U : Point → ℝ) (a M : ℝ) (ha : 0 < a)
    (hb : ∀ p : Point, 0 < p.2.2 → 4*a ≤ rad p.1 p.2.1 p.2.2 →
      |U p - u2 p.1 p.2.1 p.2.2| ≤ M + Real.log 4)
    (q : Point) (hq : rad q.1 q.2.1 q.2.2 = 4*a) :
    ∀ᶠ p in nhds q, 0 < p.2.2 → 4*a ≤ rad p.1 p.2.1 p.2.2 →
      U p - (u2 p.1 p.2.1 p.2.2 + (4*a*(M+Real.log 4+1)/rad p.1 p.2.1 p.2.2
        - 3*a^2/(rad p.1 p.2.1 p.2.2)^2)) < 0 ∧
      (u2 p.1 p.2.1 p.2.2 - (4*a*(M+Real.log 4+1)/rad p.1 p.2.1 p.2.2
        - 3*a^2/(rad p.1 p.2.1 p.2.2)^2)) - U p < 0 := by
  let g : Point → ℝ := fun p => 4*a*(M+Real.log 4+1)/rad p.1 p.2.1 p.2.2
    - 3*a^2/(rad p.1 p.2.1 p.2.2)^2
  have hrad : rad q.1 q.2.1 q.2.2 ≠ 0 := by rw [hq]; positivity
  have hc : ContinuousAt g q :=
    (continuousAt_const.div KWHBar677.rad_continuous.continuousAt hrad).sub
      (continuousAt_const.div (KWHBar677.rad_continuous.continuousAt.pow 2)
        (pow_ne_zero 2 hrad))
  have hm : M + Real.log 4 < g q := by
    have h := sphere_margin a M ha
    dsimp [g]
    rw [hq]
    linarith
  have he : ∀ᶠ p in nhds q, M + Real.log 4 < g p :=
    hc.tendsto.eventually (eventually_gt_nhds hm)
  filter_upwards [he] with p hp
  intro hy hr
  have h := abs_le.mp (hb p hy hr)
  change U p - (u2 p.1 p.2.1 p.2.2 + g p) < 0 ∧
    (u2 p.1 p.2.1 p.2.2 - g p) - U p < 0
  constructor <;> linarith only [h.1, h.2, hp]

theorem L3sphere_of_L2 (h2 : KWHBarRoute659.L2) : KWHBar677.L3sphere := by
  intro d M _hs ha hM hS2 q hq
  exact sphere_core d.scalar d.a M ha (h2 d M ha hM hS2) q hq

theorem l3sphere : KWHBar677.L3sphere := L3sphere_of_L2 KWHBar676.leaf2

theorem l3_of_L2 (h2 : KWHBarRoute659.L2) : KWHBarRoute659.L3 :=
  KWHBar677.l3_of_sphere (L3sphere_of_L2 h2)

theorem l3 : KWHBarRoute659.L3 := KWHBar677.l3_of_sphere l3sphere

theorem hbar_consumer (h1 : KWHBarRoute659.L1) (h4 : KWHBarRoute659.L4) :
    KWHBarRoute659.L6 :=
  KWHBar677.hbar_consumer h1 KWHBar676.leaf2 l3sphere h4
end KWHBar682
