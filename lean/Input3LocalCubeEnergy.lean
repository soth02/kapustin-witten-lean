import Input3AbsoluteParseval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Set
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160
noncomputable section
namespace Input3LocalFourierL2

private theorem norm_diff {b : Lattice → ℂ} (hb : Summable fun n => ‖b n‖) (j : Fin 3) :
    Summable fun n => ‖diff j b n‖ := by
  have h := (Equiv.addRight (ej j)).summable_iff.mpr hb
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _) (h.add hb)

theorem entry_synth (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s)
    (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) (r : Tangent) :
    F216 (fun n => coeff i y s n k l) r = kernel i y s r k l := by
  rw [← (entry_series i hy hy4 hs hs4 hne k l r).tsum_eq]
  simp [F216, tsum_mul_left]

theorem cube_energy (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s)
    (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) :
    (∫ r in Q 3, ‖kernel i y s r k l‖^2) = (1/216:ℝ)*∑' n, ‖coeff i y s n k l‖^2 := by
  simpa only [entry_synth i hy hy4 hs hs4 hne k l] using
    parseval (fun n => coeff i y s n k l) (summable_coeff i hy hy4 hs hs4 hne k l)

theorem cube_diff2_energy (i : Fin 5) (j : Fin 3) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s)
    (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) :
    (∫ r in Q 3, ‖dj j r ^ 2 * kernel i y s r k l‖^2) =
      (1/216:ℝ)*∑' n, ‖((diff j)^[2] (coeff i y s)) n k l‖^2 := by
  let b (n : Lattice) := coeff i y s n k l
  have h := summable_coeff i hy hy4 hs hs4 hne k l
  have h2 : Summable (fun n => ‖((diff j)^[2] b) n‖) := norm_diff (norm_diff h j) j
  have he (r : Tangent) : F216 ((diff j)^[2] b) r = dj j r^2 * kernel i y s r k l := by
    have hph : Summable (fun n => ephase r n • b n) := Summable.of_norm_bounded _ h (by
      simp [norm_smul, phase_norm, b])
    exact (iter_step159 j r 2 b hph).2.trans (congrArg ((dj j r ^ 2) * ·) (entry_synth i hy hy4 hs hs4 hne k l r))
  have hp := parseval ((diff j)^[2] b) h2
  simp_rw [he] at hp
  exact hp

theorem kernel_cont (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s)
    (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) : Continuous (fun r => kernel i y s r k l) :=
  (synth_cont _ (summable_coeff i hy hy4 hs hs4 hne k l)).congr (entry_synth i hy hy4 hs hs4 hne k l)

private theorem chord {t : ℝ} (ht : |t| ≤ Real.pi) :
    2 / Real.pi * |t| ≤ ‖Complex.exp ((t:ℂ) * Complex.I) - 1‖ := by
  rw [Complex.exp_mul_I, add_sub_right_comm]
  norm_cast
  rw [Complex.norm_add_mul_I]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← abs_pow, abs_sq]
  calc
    _ = 2 * (1 - (1 - 2 / Real.pi ^ 2 * t ^ 2)) := by ring
    _ ≤ 2 * (1 - t.cos) := by
      gcongr
      exact Real.cos_le_one_sub_mul_cos_sq ht
    _ = _ := by linear_combination -t.cos_sq_add_sin_sq

theorem phase_lower (j : Fin 3) (r : Tangent) (hr : |r j| ≤ 3) :
    2 / 3 * |r j| ≤ ‖dj j r‖ := by
  have hpos : 0 ≤ Real.pi / 3 := by positivity
  have hh : |-(Real.pi/3*r j)| ≤ Real.pi := by
    rw [abs_neg,abs_mul,abs_of_nonneg hpos]
    nlinarith [mul_le_mul_of_nonneg_left hr hpos]
  have h := chord hh
  rw [abs_neg,abs_mul,abs_of_nonneg hpos] at h
  convert h using 1
  · field_simp
    ring
  · simp only [dj, Complex.ofReal_neg]

end Input3LocalFourierL2
