import Ball459

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace PoissonC161
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Literal sign convention from C1; no unbuilt Mathlib module required. -/
noncomputable def sign (r : ℝ) : ℝ :=
  if r < 0 then -1 else if 0 < r then 1 else 0

noncomputable def reflect (x : E) : E :=
  x - (2 * x 2) • KWP7Ball459.axis 2

theorem sign_zero : sign 0 = 0 := by simp [sign]
theorem sign_one : sign 1 = 1 := by norm_num [sign]
theorem sign_neg_one : sign (-1) = -1 := by norm_num [sign]

theorem reflect_apply (x : E) (i : Fin 3) :
    reflect x i = if i = 2 then -x i else x i := by
  by_cases hi : i = 2
  · subst i
    simp [reflect, KWP7Ball459.axis, EuclideanSpace.single_apply]
    ring
  · simp [reflect, KWP7Ball459.axis, EuclideanSpace.single_apply, hi, Ne.symm hi]

/-- Literal C1 clauses; positivity and centering belong to the existence binders. -/
noncomputable def C1 (a : ℝ) (c : E) (A : ℝ) (h : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 h (Metric.ball c a) ∧
  (∀ x ∈ Metric.ball c a, KWP7Ball459.lap h x = 0) ∧
  (∀ x ∈ Metric.ball c a, h (reflect x) = -h x ∧ |h x| ≤ A) ∧
  (∀ x ∈ Metric.ball c a, x 2 = 0 → h x = 0) ∧
  (∀ x ∈ Metric.ball c a, 0 < x 2 → 0 ≤ h x) ∧
  (∀ xi ∈ Metric.sphere c a, xi 2 ≠ 0 →
    Tendsto h (nhdsWithin xi (Metric.ball c a)) (nhds (A * sign (xi 2))))

theorem zero_fixture (a : ℝ) (c : E) : C1 a c 0 (fun _ => 0) := by
  refine ⟨contDiffOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [KWP7Ball459.lap]
  · intro x hx
    simp
  · intro x hx hplane
    rfl
  · intro x hx hupper
    exact le_rfl
  · intro xi hxi hheight
    simpa using (tendsto_const_nhds : Tendsto (fun _ : E => (0 : ℝ))
      (nhdsWithin xi (Metric.ball c a)) (nhds 0))

theorem one_nonmember : ¬ C1 1 0 1 (fun _ => 1) := by
  intro h
  have hodd := (h.2.2.1 0 (by simp)).1
  norm_num at hodd

theorem zero_consumer (a : ℝ) (c : E) (_ha : 0 < a) (_hc : c 2 = 0) :
    ∃ h : E → ℝ, C1 a c 0 h := ⟨fun _ => 0, zero_fixture a c⟩

end PoissonC161
