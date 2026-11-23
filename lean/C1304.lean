import Transport304

/-!
Job 304, step 2: the same-witness six-conjunct join.  Bound and join text follow
Assembly301 lines 66-97 (which elaborated in job 301 apart from `scaled_interior`); only the
namespace and the transport reference change.  Mass, trace and reflection are not reproved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators

namespace PoissonC1304
open PoissonC161

theorem sign_measurable : Measurable (fun w : S => sign ((w : E) 2)) := by
  have hc : Measurable (fun w : S => (w : E) 2) :=
    ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val).measurable
  unfold sign
  exact Measurable.ite (measurableSet_lt hc measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hc) measurable_const measurable_const)

theorem unit_bound (x : E) (hx : ‖x‖ < 1) : |PoissonReflection166.hUnit x| ≤ 1 :=
  KWPoissonMass296.bounded_weight x hx _ sign_measurable 1 (by norm_num)
    (fun w => PoissonReflection166.sign_abs_le ((w : E) 2))

theorem scaled_bound (a : ℝ) (c : E) (A : ℝ) (ha : 0 < a) (hA : 0 ≤ A)
    (x : E) (hx : x ∈ Metric.ball c a) : |PoissonReflection166.hScaled a c A x| ≤ A := by
  rw [PoissonReflection166.hScaled, abs_mul, abs_of_nonneg hA]
  exact (mul_le_mul_of_nonneg_left
    (unit_bound _ (PoissonReflection166.scaled_argument_mem a c x ha hx)) hA).trans_eq
      (mul_one A)

/-- Literal K2: every clause of C1 holds for the prescribed single witness. -/
theorem scaled_C1 (a : ℝ) (c : E) (A : ℝ)
    (ha : 0 < a) (hc : c 2 = 0) (hA : 0 ≤ A) :
    PoissonC161.C1 a c A (PoissonReflection166.hScaled a c A) := by
  have hi := scaled_interior a c A ha
  have hr := PoissonReflection166.reflection_sign_consumer a c A ha hc hA
  exact ⟨hi.1, hi.2, fun x hx => ⟨hr.1 x hx, scaled_bound a c A ha hA x hx⟩,
    hr.2.1, hr.2.2, PoissonC1301.sixth a c A ha hc hA⟩

/-- The inherited existential, without changing the witness. -/
theorem exists_C1 (a : ℝ) (c : E) (A : ℝ)
    (ha : 0 < a) (hc : c 2 = 0) (hA : 0 ≤ A) :
    ∃ h : E → ℝ, PoissonC161.C1 a c A h :=
  ⟨PoissonReflection166.hScaled a c A, scaled_C1 a c A ha hc hA⟩

end PoissonC1304
