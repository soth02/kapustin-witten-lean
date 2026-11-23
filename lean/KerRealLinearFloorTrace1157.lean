import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace KerRealLinearFloorTrace1157

/-- The explicit zero extension has a continuous zero trace on the entire floor.
The carrier has its native Pi topology; coordinate 2 is height. -/
theorem continuous_zero_floor_extension
    (h : (Fin 3 → ℝ) → ℝ)
    (hc : ContinuousOn h {z : Fin 3 → ℝ | 0 < z 2})
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ z : Fin 3 → ℝ, 0 < z 2 → 0 ≤ h z ∧ h z ≤ K * z 2) :
    let e : (Fin 3 → ℝ) → ℝ := fun z => if 0 < z 2 then h z else 0
    ContinuousOn e {z : Fin 3 → ℝ | 0 ≤ z 2} ∧
      (∀ z : Fin 3 → ℝ, 0 < z 2 → e z = h z) ∧
      (∀ z : Fin 3 → ℝ, z 2 = 0 → e z = 0) := by
  classical
  dsimp only
  let e : (Fin 3 → ℝ) → ℝ := fun z => if 0 < z 2 then h z else 0
  have he_pos (z : Fin 3 → ℝ) (hz : 0 < z 2) : e z = h z := by
    simp only [e, if_pos hz]
  have he_floor (z : Fin 3 → ℝ) (hz : z 2 = 0) : e z = 0 := by
    simp only [e, hz, lt_self_iff_false, if_false]
  have hlo : ∀ z, 0 ≤ e z := by
    intro z
    by_cases hz : 0 < z 2
    · rw [he_pos z hz]
      exact (hb z hz).1
    · simp only [e, if_neg hz, le_refl]
  have hhi : ∀ z, e z ≤ K * |z 2| := by
    intro z
    by_cases hz : 0 < z 2
    · rw [he_pos z hz, abs_of_pos hz]
      exact (hb z hz).2
    · simp only [e, if_neg hz]
      exact mul_nonneg hK (abs_nonneg _)
  have hu : Continuous (fun z : Fin 3 → ℝ => K * |z 2|) :=
    continuous_const.mul (continuous_apply 2).abs
  have hopen : IsOpen {z : Fin 3 → ℝ | 0 < z 2} :=
    isOpen_lt continuous_const (continuous_apply 2)
  have he_cont : ContinuousOn e {z : Fin 3 → ℝ | 0 ≤ z 2} := by
    intro a ha
    by_cases hap : 0 < a 2
    · have heq : e =ᶠ[𝓝 a] h := by
        filter_upwards [hopen.mem_nhds hap] with z hz
        exact he_pos z hz
      exact ((hc.continuousAt (hopen.mem_nhds hap)).congr_of_eventuallyEq
        heq).continuousWithinAt
    · have ha0 : a 2 = 0 := le_antisymm (le_of_not_gt hap) ha
      have hut : Tendsto (fun z : Fin 3 → ℝ => K * |z 2|) (𝓝 a) (𝓝 0) := by
        simpa only [ha0, abs_zero, mul_zero] using
          (hu.continuousAt : ContinuousAt (fun z : Fin 3 → ℝ => K * |z 2|) a).tendsto
      have het : Tendsto e (𝓝 a) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hut hlo hhi
      have hea : ContinuousAt e a := by
        simpa only [ContinuousAt, he_floor a ha0] using het
      exact hea.continuousWithinAt
  exact ⟨he_cont, he_pos, he_floor⟩

end KerRealLinearFloorTrace1157
