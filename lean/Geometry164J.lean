import Main150J
import Gradient482

set_option autoImplicit false
open scoped Topology
open Filter Set
namespace KWS3Flat164
open KWTargetApproximation KWTargetBoundary KWEnergyStepC3AK083N361

noncomputable def boundaryEmbed (z : ℂ) : BoundaryPoint := ![0,z.re,z.im]
noncomputable def disk (z : ℂ) (r : ℝ) : Set BoundaryPoint :=
  boundaryEmbed '' Metric.closedBall z r

theorem disk_compact (z : ℂ) (r : ℝ) : IsCompact (disk z r) := by
  apply (isCompact_closedBall z r).image
  unfold boundaryEmbed
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact continuous_const
  · exact Complex.continuous_re
  · exact Complex.continuous_im

theorem disk_avoids (a : ℝ) (ha : 0 < a) (p : ℝ) (hp : p^2 = a^2)
    (z : ℂ) (hz : 0 < ‖z - (p : ℂ)‖) (hza : ‖z - (p : ℂ)‖ ≤ a)
    (v : ℂ) (hv : v ∈ Metric.closedBall z (‖z - (p : ℂ)‖ / 2)) :
    v - (p : ℂ) ≠ 0 ∧ v + (p : ℂ) ≠ 0 := by
  have hdist : ‖v-z‖ ≤ ‖z-(p:ℂ)‖ / 2 := by simpa [dist_eq_norm] using hv
  have htri := norm_add_le (z-v) (v-(p:ℂ))
  rw [sub_add_sub_cancel, norm_sub_rev z v] at htri
  constructor
  · intro h
    rw [h, norm_zero] at htri
    linarith
  · intro h
    have hvp : v = -(p:ℂ) := eq_neg_of_add_eq_zero_left h
    have htri2 := norm_add_le ((p:ℂ)-z) (z+(p:ℂ))
    have he : (p:ℂ)-z+(z+(p:ℂ)) = (2*p:ℝ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul] at htri2
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)] at htri2
    have habs : |p| = a := by nlinarith [sq_abs p, abs_nonneg p]
    rw [habs, norm_sub_rev (p:ℂ) z] at htri2
    have he2 : ‖z+(p:ℂ)‖ = ‖v-z‖ := by rw [hvp]; rw [← norm_neg]; congr 1; ring
    rw [he2] at htri2
    linarith

end KWS3Flat164
