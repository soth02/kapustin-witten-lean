import BindingAPI1157

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
namespace BallMeanBinding1157

def e : E ≃ᵐ P := EuclideanSpace.measurableEquiv (Fin 3)

theorem norm_sq_coordinates (w z : P) :
    ‖e.symm w - e.symm z‖^2 = ∑ j : Fin 3, (w j - z j)^2 := by
  convert PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (e.symm w - e.symm z) using 1
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rfl

theorem qball_iff_euc (w z : P) (r : ℝ) (hr : 0 < r) :
    w ∈ qball z r ↔ e.symm w ∈ Metric.ball (e.symm z) r := by
  change (∑ j : Fin 3, (w j - z j)^2 < r^2) ↔ _
  rw [← norm_sq_coordinates, Metric.mem_ball, dist_eq_norm]
  exact sq_lt_sq₀ (norm_nonneg _) hr.le

theorem ball_preimage (z : P) (r : ℝ) (hr : 0 < r) :
    e ⁻¹' qball z r = Metric.ball (e.symm z) r := by
  ext x
  simpa only [mem_preimage, e.symm_apply_apply] using qball_iff_euc (e x) z r hr

theorem qball_measurable (z : P) (r : ℝ) (hr : 0 < r) : MeasurableSet (qball z r) := by
  have he : qball z r = e.symm ⁻¹' Metric.ball (e.symm z) r := by
    ext w
    exact qball_iff_euc w z r hr
  rw [he]
  exact e.symm.measurable measurableSet_ball

theorem restricted_transport (z : P) (r : ℝ) (hr : 0 < r) :
    MeasurePreserving e (volume.restrict (Metric.ball (e.symm z) r))
      (volume.restrict (qball z r)) := by
  have hm : MeasurePreserving e := PiLp.volume_preserving_equiv (Fin 3)
  simpa only [ball_preimage z r hr] using hm.restrict_preimage (qball_measurable z r hr)

theorem integral_transport (h : P → ℝ) (z : P) (r : ℝ) (hr : 0 < r) :
    (∫ u in Metric.ball (e.symm z) r, h (e u)) = ∫ w in qball z r, h w :=
  (restricted_transport z r hr).integral_comp e.measurableEmbedding h

theorem qball_volume (z : P) (r : ℝ) (hr : 0 < r) :
    volume (qball z r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  have hm : MeasurePreserving e := PiLp.volume_preserving_equiv (Fin 3)
  have hv := hm.measure_preimage (qball_measurable z r hr).nullMeasurableSet
  rw [ball_preimage z r hr] at hv
  rw [← hv]
  exact EuclideanSpace.volume_ball_fin_three _ _

theorem qball_volume_real (z : P) (r : ℝ) (hr : 0 < r) :
    (volume (qball z r)).toReal = (Real.pi * 4 / 3) * r^3 := by
  rw [qball_volume z r hr, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem qball_volume_half_height (z : P) (hz : z ∈ H) :
    (volume (qball z (z 2 / 2))).toReal = Real.pi * (z 2)^3 / 6 := by
  rw [qball_volume_real z (z 2 / 2) (by change 0 < z 2 at hz; linarith)]
  ring

theorem height_closed (z w : P) (r : ℝ) (hz : z ∈ H) (hr : 0 < r)
    (hry : r ≤ z 2 / 2) (hw : w ∈ qclosedBall z r) :
    z 2 / 2 ≤ w 2 ∧ w 2 ≤ 3 * z 2 / 2 ∧ w ∈ H := by
  have ht : (w 2 - z 2)^2 ≤ ∑ j : Fin 3, (w j - z j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (w j - z j)) (Finset.mem_univ 2)
  have hb : (w 2 - z 2)^2 ≤ r^2 := le_trans ht hw
  have hab : |w 2 - z 2| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by simpa using hb)
  have hl := (abs_le.mp hab).1
  have hu := (abs_le.mp hab).2
  change 0 < z 2 at hz
  change z 2 / 2 ≤ w 2 ∧ w 2 ≤ 3 * z 2 / 2 ∧ 0 < w 2
  constructor
  · linarith
  constructor <;> linarith

theorem pi_ball_member : (![3/4, 3/4, 2] : P) ∈ Metric.ball ![0, 0, 2] 1 := by
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0:ℝ) < 1)]
  intro j
  fin_cases j <;> norm_num [Real.dist_eq, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

end BallMeanBinding1157

set_option pp.fullNames true
#check @MeasureTheory.MeasurePreserving.measure_preimage
#check @ContDiffAt.fderiv
#check @ContDiffOn.contDiffAt
#check @PiLp.continuousLinearEquiv
