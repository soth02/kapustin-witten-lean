import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory Metric

namespace Input2SphereMemLp581

theorem continuous_bound_sphere {E : Type*} [NormedAddCommGroup E]
    (g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → E) (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖g n‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).exists_bound_of_continuousOn
      hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun n => (hC n (Set.mem_univ n)).trans (le_max_left _ _)⟩

theorem continuous_memLp_sphere {E : Type*} [NormedAddCommGroup E]
    (g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → E) (hg : Continuous g)
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (p : ENNReal) :
    MemLp g p ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict S) := by
  obtain ⟨M, -, hM⟩ := continuous_bound_sphere g hg
  exact MemLp.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)

end Input2SphereMemLp581
