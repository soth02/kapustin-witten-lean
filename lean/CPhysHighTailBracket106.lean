import CPhysData
import CPhysFrameSquareBound106

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysHighTailBracket106
open KWCPhys363

/-- The coefficient interval also includes the two boundary faces. -/
theorem a_range_closed (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    -2 ≤ a h ∧ a h ≤ 0 := by
  have hsq : h ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hh0 (sub_nonneg.mpr hh1)]
  have hq : 0 < q h := by
    dsimp [q]
    nlinarith [sq_nonneg h]
  unfold a
  constructor
  · apply (le_div_iff₀ hq).2
    dsimp [p, q]
    nlinarith [sq_nonneg h]
  · apply (div_le_iff₀ hq).2
    dsimp [p]
    nlinarith

theorem coefficient_bound (b : ℝ) (hb0 : -2 ≤ b) (hb1 : b ≤ 0) :
    |(15 / 16 : ℝ)| + |15 / 16 + b| ≤ 2 := by
  have habs : |(15 / 16 : ℝ) + b| ≤ 17 / 16 := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16)]
  linarith

theorem point_expansion (c : ℝ) (z w : ℂ) :
    (starRingEnd ℂ z * ((c : ℂ) * z - (2 * Complex.I) * w)).re =
      c * ‖z‖ ^ 2 + 2 * (starRingEnd ℂ z * w).im := by
  have heq : starRingEnd ℂ z * ((c : ℂ) * z - (2 * Complex.I) * w) =
      (c : ℂ) * (starRingEnd ℂ z * z) -
        (2 * Complex.I) * (starRingEnd ℂ z * w) := by ring
  rw [heq, Complex.conj_mul']
  simp [Complex.mul_re, Complex.mul_im]
  left
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem quadratic_expansion (c : ℝ) (u v : C24) :
    (∑ k : Fin 24, starRingEnd ℂ (u k) *
      (((c : ℂ) • u - (2 * Complex.I) • v) k)).re =
      c * square u + 2 * (∑ k : Fin 24, starRingEnd ℂ (u k) * v k).im := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
    point_expansion, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.im_sum, square]

theorem high_tail_bracket_lower_bound
    (n : ℤ) (hn : 4 ≤ n) (h : ℝ)
    (hh0 : 0 < h) (hh1 : h < 1) (u : KWCPhys363.C24) :
    (7 / 2 : ℝ) * KWCPhys363.square u ≤
      (∑ k : Fin 24, starRingEnd ℂ (u k) *
        (((((15 / 16 : ℝ) * ((n : ℝ) + 4) : ℝ) : ℂ) • u -
          (2 * Complex.I) •
            KWCPhys363.mv
              ((15 / 16 : ℝ) • KWCPhys363.G +
                KWCPhys363.a h • KWCPhys363.L) u) k)).re := by
  obtain ⟨ha0, ha1⟩ := a_range_closed h hh0.le hh1.le
  have hc := coefficient_bound (a h) ha0 ha1
  have hs : 0 ≤ square u := Finset.sum_nonneg (fun k _ => sq_nonneg ‖u k‖)
  have hp := CPhysFrameSquareBound106.frame_combination_pairing_bound (15 / 16) (a h) u
  have hp2 := hp.trans (mul_le_mul_of_nonneg_right hc hs)
  have him := (abs_le.mp (Complex.abs_im_le_norm
    (∑ k : Fin 24, starRingEnd ℂ (u k) *
      mv ((15 / 16 : ℝ) • G + a h • L) u k))).1
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [quadratic_expansion]
  have hscalar : (7 / 2 : ℝ) ≤ (15 / 16 : ℝ) * ((n : ℝ) + 4) - 4 := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hscalar hs
  nlinarith

end CPhysHighTailBracket106
