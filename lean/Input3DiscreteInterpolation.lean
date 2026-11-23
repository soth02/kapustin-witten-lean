import Input3LocalCubeEnergy
open MeasureTheory GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160
open Input3LocalFourierL2
set_option autoImplicit false
noncomputable section
namespace Input3DiscreteInterpolation

theorem diff_abs {b : Lattice → ℂ} (hb : Summable fun n => ‖b n‖) (j : Fin 3) :
    Summable fun n => ‖diff j b n‖ := by
  have h := (Equiv.addRight (ej j)).summable_iff.mpr hb
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _) (h.add hb)

theorem interp (b : Lattice → ℂ) (hb : Summable fun n => ‖b n‖) (j : Fin 3) (t : ℝ) (ht : 0<t) :
    (∑' n, ‖diff j b n‖^2) ≤ t^2*(∑' n, ‖b n‖^2)+(t⁻¹)^2*(∑' n, ‖(diff j)^[2] b n‖^2) := by
  let b1 := diff j b
  let b2 := (diff j)^[2] b
  have h1 := diff_abs hb j
  have h2 := diff_abs h1 j
  have hsa (r : Tangent) : Summable (fun n => ephase r n • b n) := Summable.of_norm_bounded _ hb
    (by simp [norm_smul,phase_norm])
  have he (r : Tangent) (m : ℕ) := (iter_step159 j r m b (hsa r)).2
  have P (r : Tangent) : ‖F216 b1 r‖^2≤t^2*‖F216 b r‖^2+(t⁻¹)^2*‖F216 b2 r‖^2 := by
    have e1 : F216 b1 r=dj j r*F216 b r := by simpa only [Function.iterate_one,pow_one,b1] using he r 1
    have e2 : F216 b2 r=dj j r^2*F216 b r := he r 2
    rw [e1,e2,norm_mul,norm_mul,norm_pow]
    have htinv : t*t⁻¹=1 := mul_inv_cancel₀ ht.ne'
    have h := sq_nonneg (t - t⁻¹*‖dj j r‖^2)
    have hq : ‖dj j r‖^2≤t^2+(t⁻¹)^2*‖dj j r‖^4 := by
      nlinarith only [h,congrArg (fun u : ℝ => u*‖dj j r‖^2) htinv,sq_nonneg ‖dj j r‖]
    nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg ‖F216 b r‖)]
  have I := integrableOn_Q_of_continuous 3 ((synth_cont b hb).norm.pow 2)
  have I1 := integrableOn_Q_of_continuous 3 ((synth_cont b1 h1).norm.pow 2)
  have I2 := integrableOn_Q_of_continuous 3 ((synth_cont b2 h2).norm.pow 2)
  have hi := integral_mono I1 ((I.const_mul (t^2)).add (I2.const_mul ((t⁻¹)^2))) P
  simp only [Pi.add_apply] at hi
  rw [integral_add (I.const_mul _) (I2.const_mul _),integral_const_mul,integral_const_mul,
    parseval b1 h1,parseval b hb,parseval b2 h2] at hi
  change (1/216:ℝ)*(∑' n, ‖b1 n‖^2)≤t^2*((1/216:ℝ)*(∑' n, ‖b n‖^2))+(t⁻¹)^2*((1/216:ℝ)*(∑' n, ‖b2 n‖^2)) at hi
  change (∑' n, ‖b1 n‖^2)≤t^2*(∑' n, ‖b n‖^2)+(t⁻¹)^2*(∑' n, ‖b2 n‖^2)
  linarith only [hi]

end Input3DiscreteInterpolation
