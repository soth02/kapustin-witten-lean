import Kernel161

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace PoissonReflectionConsumer166
open PoissonC161

/-- Independently specified literal reflection/sign projection of C1. -/
noncomputable def Rows (a : ℝ) (c : E) (h : E → ℝ) : Prop :=
  (∀ x ∈ Metric.ball c a, h (reflect x) = -h x) ∧
  (∀ x ∈ Metric.ball c a, x 2 = 0 → h x = 0) ∧
  (∀ x ∈ Metric.ball c a, 0 < x 2 → 0 ≤ h x)

theorem C1_split (a : ℝ) (c : E) (A : ℝ) (h : E → ℝ) :
    C1 a c A h ↔
      Rows a c h ∧
      ContDiffOn ℝ 2 h (Metric.ball c a) ∧
      (∀ x ∈ Metric.ball c a, KWP7Ball459.lap h x = 0) ∧
      (∀ x ∈ Metric.ball c a, |h x| ≤ A) ∧
      (∀ xi ∈ Metric.sphere c a, xi 2 ≠ 0 →
        Tendsto h (nhdsWithin xi (Metric.ball c a)) (nhds (A * sign (xi 2)))) := by
  unfold C1 Rows
  constructor
  · rintro ⟨hreg, hlap, hb, hzero, hpos, htrace⟩
    exact ⟨⟨fun x hx => (hb x hx).1, hzero, hpos⟩, hreg, hlap,
      fun x hx => (hb x hx).2, htrace⟩
  · rintro ⟨⟨hodd, hzero, hpos⟩, hreg, hlap, hb, htrace⟩
    exact ⟨hreg, hlap, fun x hx => ⟨hodd x hx, hb x hx⟩, hzero, hpos, htrace⟩

theorem rows_zero (a : ℝ) (c : E) : Rows a c (fun _ => 0) := by
  simp [Rows]

theorem rows_one_nonmember : ¬ Rows 1 0 (fun _ => 1) := by
  intro h
  have ho := h.1 0 (by simp)
  norm_num at ho

end PoissonReflectionConsumer166
