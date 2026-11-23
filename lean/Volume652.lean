import Final635
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace KWVolume652

noncomputable def splitEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (n+1)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.measurableEquiv (Fin (n+1))).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin n)).symm))

theorem split_measurePreserving (n : ℕ) : MeasurePreserving (splitEquiv n) := by
  exact ((MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).comp
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n+1))))

theorem split_norm_sq (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖(splitEquiv n).symm (t,z)‖ ^ 2 = t^2 + ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_succAbove _ (0 : Fin (n+1))]
  change (t * t + ∑ i : Fin n, z i * z i) = t^2 + ‖z‖^2
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, pow_two]

theorem integral_split (n : ℕ) (f : EuclideanSpace ℝ (Fin (n+1)) → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ t : ℝ, ∫ z : EuclideanSpace ℝ (Fin n), f ((splitEquiv n).symm (t,z)) := by
  have hm := (split_measurePreserving n).symm
  have hi : Integrable (fun p => f ((splitEquiv n).symm p)) :=
    (hm.integrable_comp_emb (splitEquiv n).symm.measurableEmbedding).2 hf
  rw [← hm.integral_comp (splitEquiv n).symm.measurableEmbedding f,
    Measure.volume_eq_prod, integral_prod _ hi]

theorem split_mem_ball (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (splitEquiv n).symm (t,z) ∈ ball 0 1 ↔ t^2 + ‖z‖^2 < 1 := by
  simp only [mem_ball, dist_zero_right]
  have h := split_norm_sq n t z
  constructor <;> intro hb
  · nlinarith [norm_nonneg ((splitEquiv n).symm (t,z))]
  · nlinarith [norm_nonneg ((splitEquiv n).symm (t,z))]

theorem sq_add_lt_one (t r : ℝ) (hr : 0 ≤ r) :
    t^2 + r^2 < 1 ↔ r < Real.sqrt (1-t^2) := by
  constructor
  · intro h
    exact (Real.lt_sqrt hr).2 (by linarith)
  · intro h
    have hp : 0 < Real.sqrt (1-t^2) := lt_of_le_of_lt hr h
    have hq := (Real.sqrt_pos).1 hp
    have hs := Real.sq_sqrt hq.le
    nlinarith

theorem slice_ball (n : ℕ) (t : ℝ) :
    (fun z : EuclideanSpace ℝ (Fin n) =>
      (ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1).indicator (fun _ => (1:ℝ)) ((splitEquiv n).symm (t,z))) =
    (ball 0 (Real.sqrt (1-t^2))).indicator (fun _ => (1:ℝ)) := by
  funext z
  have he : (splitEquiv n).symm (t,z) ∈ ball 0 1 ↔ z ∈ ball 0 (Real.sqrt (1-t^2)) := by
    rw [split_mem_ball, sq_add_lt_one t ‖z‖ (norm_nonneg z)]
    simp
  by_cases h : z ∈ ball 0 (Real.sqrt (1-t^2))
  · simp [Set.indicator_of_mem, h, he.mpr h]
  · simp [Set.indicator_of_not_mem, h, mt he.mp h]

theorem volume_slice (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).real (ball 0 1) =
    ∫ t : ℝ, (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 (Real.sqrt (1-t^2))) := by
  have hi : Integrable ((ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const.2 (Or.inr measure_ball_lt_top))
  have he := integral_split n _ hi
  simp only [slice_ball, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one] at he
  exact he

end KWVolume652
