import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntCover226

/-- Squared distance from `ζ` to the real point `c`, in coordinates. -/
theorem norm_sub_ofReal_sq (ζ : ℂ) (c : ℝ) :
    ‖ζ - (c : ℂ)‖ ^ 2 = (ζ.re - c) ^ 2 + ζ.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Triangle inequality between two real centres: `|c - d| ≤ ‖ζ - c‖ + ‖ζ - d‖`. -/
theorem abs_sub_le_norm_add_norm (ζ : ℂ) (c d : ℝ) :
    |c - d| ≤ ‖ζ - (c : ℂ)‖ + ‖ζ - (d : ℂ)‖ := by
  have h := norm_sub_le (ζ - (d : ℂ)) (ζ - (c : ℂ))
  have e : (ζ - (d : ℂ)) - (ζ - (c : ℂ)) = ((c - d : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- `‖ζ‖ ≤ ‖ζ - c‖ + |c|` for a real centre `c`. -/
theorem norm_le_norm_sub_add_abs (ζ : ℂ) (c : ℝ) :
    ‖ζ‖ ≤ ‖ζ - (c : ℂ)‖ + |c| := by
  have h := norm_sub_norm_le ζ (c : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  linarith

theorem kci_cover226 (a lam y : ℝ) (ha : 0 < a) (hlam : 0 < lam) (hy : 0 < y) (ζ : ℂ) :
    (3 * lam * y ≤ 2 * a → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      lam * y ≤ ‖ζ - ((s * a : ℝ) : ℂ)‖ → ‖ζ - ((s * a : ℝ) : ℂ)‖ < 2 * lam * y →
        lam ^ 2 * y ^ 2 ≤ (ζ.re - a) ^ 2 + ζ.im ^ 2 ∧
          lam ^ 2 * y ^ 2 ≤ (ζ.re + a) ^ 2 + ζ.im ^ 2) ∧
    (((ζ.re - a) ^ 2 + ζ.im ^ 2 < lam ^ 2 * y ^ 2 ∨
        (ζ.re + a) ^ 2 + ζ.im ^ 2 < lam ^ 2 * y ^ 2) →
      ‖ζ‖ < a + lam * y) ∧
    (a + lam * y ≤ ‖ζ‖ →
      lam ^ 2 * y ^ 2 ≤ (ζ.re - a) ^ 2 + ζ.im ^ 2 ∧
        lam ^ 2 * y ^ 2 ≤ (ζ.re + a) ^ 2 + ζ.im ^ 2) ∧
    (2 * a < 3 * lam * y → 2 * (a + lam * y) ≤ 5 * lam * y) := by
  have hL : 0 < lam * y := mul_pos hlam hy
  have hLL : lam ^ 2 * y ^ 2 = (lam * y) ^ 2 := by ring
  -- squared distances to the two strands `a` and `-a`
  have hA : ‖ζ - (a : ℂ)‖ ^ 2 = (ζ.re - a) ^ 2 + ζ.im ^ 2 := norm_sub_ofReal_sq ζ a
  have hB : ‖ζ - ((-a : ℝ) : ℂ)‖ ^ 2 = (ζ.re + a) ^ 2 + ζ.im ^ 2 := by
    rw [norm_sub_ofReal_sq]; ring
  -- triangle inequalities
  have tAB : 2 * a ≤ ‖ζ - (a : ℂ)‖ + ‖ζ - ((-a : ℝ) : ℂ)‖ := by
    have h := abs_sub_le_norm_add_norm ζ a (-a)
    have e : |a - -a| = 2 * a := by
      rw [abs_of_pos (by linarith)]; ring
    linarith
  have h0A : ‖ζ‖ ≤ ‖ζ - (a : ℂ)‖ + a := by
    have h := norm_le_norm_sub_add_abs ζ a
    rwa [abs_of_pos ha] at h
  have h0B : ‖ζ‖ ≤ ‖ζ - ((-a : ℝ) : ℂ)‖ + a := by
    have h := norm_le_norm_sub_add_abs ζ (-a)
    rwa [abs_neg, abs_of_pos ha] at h
  -- squaring a lower bound by `lam * y`
  have sqA : lam * y ≤ ‖ζ - (a : ℂ)‖ → lam ^ 2 * y ^ 2 ≤ (ζ.re - a) ^ 2 + ζ.im ^ 2 := by
    intro h
    rw [hLL, ← hA]
    exact pow_le_pow_left₀ hL.le h 2
  have sqB : lam * y ≤ ‖ζ - ((-a : ℝ) : ℂ)‖ →
      lam ^ 2 * y ^ 2 ≤ (ζ.re + a) ^ 2 + ζ.im ^ 2 := by
    intro h
    rw [hLL, ← hB]
    exact pow_le_pow_left₀ hL.le h 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- LOW annuli lie off both cones
    intro h3 s hs hlo hhi
    rcases hs with rfl | rfl
    · simp only [one_mul] at hlo hhi
      exact ⟨sqA hlo, sqB (by linarith)⟩
    · simp only [neg_one_mul] at hlo hhi
      exact ⟨sqA (by linarith), sqB hlo⟩
  · -- every cone point lies in the ball `B(0, a + lam * y)`
    intro h
    rcases h with h | h
    · have hn : ‖ζ - (a : ℂ)‖ < lam * y := by
        by_contra hc
        push_neg at hc
        have := sqA hc
        linarith
      linarith
    · have hn : ‖ζ - ((-a : ℝ) : ℂ)‖ < lam * y := by
        by_contra hc
        push_neg at hc
        have := sqB hc
        linarith
      linarith
  · -- the HIGH exterior lies off both cones
    intro h
    exact ⟨sqA (by linarith), sqB (by linarith)⟩
  · -- HIGH radius bound
    intro h
    linarith

end KerRealKCIntCover226
