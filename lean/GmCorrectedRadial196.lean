import GmHalflineProductSixJet175
import GmWeightedUpperCorrection180
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmCorrectedRadial196

theorem signed_corrected_radial_sixjet196 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ F G R : ℝ → ℝ,
        (F = GmOffDiagSym159.Rp a ∨ F = GmOffDiagSym159.Rm a) →
        (G = GmOffDiagSym159.Vp a ∨ G = GmOffDiagSym159.Vm a) →
        (R = GmOffDiagSym159.Rp a ∨ R = GmOffDiagSym159.Rm a) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ b : Bool, (if b then s ≤ y else y ≤ s) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ f : ℝ → ℝ,
        f = (fun t : ℝ => σ * (if b then
          G (t * y) * F (t * s) -
            R (t * y) * F (t * s) * GmOffDiagSym159.qa a t
        else
          F (t * y) * G (t * s) -
            F (t * y) * R (t * s) * GmOffDiagSym159.qa a t)) →
        (∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6 f l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          |iteratedDeriv m f l| ≤
            C * (l⁻¹)^m * Real.exp (-(|y - s| * l) / 2) := by
  intro c hc hc2
  obtain ⟨CH, hCH, hH⟩ := GmHalflineProductSixJet175.halfline_product_sixjet175 c hc hc2
  obtain ⟨CU, hCU, hU⟩ := GmWeightedUpperCorrection180.weighted_upper_correction_sixjet180 c hc hc2
  refine ⟨CH + CU, add_pos hCH hCU, ?_⟩
  intro a ha F G R hF hG hR y s hy hy' hs hs' b hbs σ hσ f hf
  subst f
  let H : ℝ → ℝ := fun t => if b then G (t*y)*F (t*s) else F (t*y)*G (t*s)
  let U : ℝ → ℝ := fun t => if b then R (t*y)*F (t*s)*GmOffDiagSym159.qa a t
    else F (t*y)*R (t*s)*GmOffDiagSym159.qa a t
  have hHp : (∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6 H l) ∧
      ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
        |iteratedDeriv m H l| ≤ CH*(l⁻¹)^m*Real.exp (-(|y-s| *l)/2) := by
    cases b
    · simpa [H, abs_of_nonpos (show y-s ≤ 0 by simpa using sub_nonpos.mpr hbs), neg_sub]
        using hH a ha F G hF hG y s hy hy' hs hs' hbs
    · simpa [H, abs_of_nonneg (show 0 ≤ y-s by simpa using sub_nonneg.mpr hbs), mul_comm]
        using hH a ha F G hF hG s y hs hs' hy hy' hbs
  have hUp : (∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6 U l) ∧
      ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
        l^m*|iteratedDeriv m U l| ≤ CU*Real.exp (-((8-y-s)*l)/2) := by
    cases b
    · simpa [U] using hU a ha F R hF hR y s hy hy' hs hs'
    · simpa [U] using hU a ha R F hR hF y s hy hy' hs hs'
  have gap : |y-s| ≤ 8-y-s := by
    apply abs_le.mpr
    constructor <;> linarith
  have ub (m : ℕ) (hm : m ≤ 6) (l : ℝ) (hl : 1 ≤ l) :
      |iteratedDeriv m U l| ≤ CU*(l⁻¹)^m*Real.exp (-(|y-s| *l)/2) := by
    have hl0 : 0 ≤ l := by linarith
    have he : Real.exp (-((8-y-s)*l)/2) ≤ Real.exp (-(|y-s| *l)/2) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right gap hl0])
    have hb := mul_le_mul_of_nonneg_left (hUp.2 m hm l hl)
      (pow_nonneg (inv_nonneg.mpr hl0) m)
    have cancel : (l⁻¹)^m*l^m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (show l ≠ 0 by linarith), one_pow]
    calc
      _ = (l⁻¹)^m*(l^m*|iteratedDeriv m U l|) := by rw [← mul_assoc, cancel, one_mul]
      _ ≤ (l⁻¹)^m*(CU*Real.exp (-((8-y-s)*l)/2)) := hb
      _ ≤ (l⁻¹)^m*(CU*Real.exp (-(|y-s| *l)/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hCU.le) (by positivity)
      _ = _ := by ring
  have eqf : (fun t : ℝ => σ * (if b then
      G (t*y)*F (t*s)-R (t*y)*F (t*s)*GmOffDiagSym159.qa a t else
      F (t*y)*G (t*s)-F (t*y)*R (t*s)*GmOffDiagSym159.qa a t)) =
      (fun t => σ * (H t - U t)) := by funext t; cases b <;> rfl
  rw [eqf]
  have smooth (l : ℝ) (hl : 1 ≤ l) : ContDiffAt ℝ 6 (fun t => σ*(H t-U t)) l :=
    contDiffAt_const.mul ((hHp.1 l hl).sub (hUp.1 l hl))
  refine ⟨smooth, ?_⟩
  intro m hm l hl
  have hm' : (m : WithTop ℕ∞) ≤ 6 := by exact_mod_cast hm
  have hHm := (hHp.1 l hl).of_le hm'
  have hUm := (hUp.1 l hl).of_le hm'
  have hsigma : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [iteratedDeriv_const_mul (hHm.sub hUm), abs_mul, hsigma, one_mul]
  change |iteratedDeriv m (H-U) l| ≤ _
  rw [iteratedDeriv_sub hHm hUm]
  calc
    _ ≤ |iteratedDeriv m H l| + |iteratedDeriv m U l| := by
      simpa using abs_sub_le (iteratedDeriv m H l) 0 (iteratedDeriv m U l)
    _ ≤ CH*(l⁻¹)^m*Real.exp (-(|y-s| *l)/2) + CU*(l⁻¹)^m*Real.exp (-(|y-s| *l)/2) :=
      add_le_add (hHp.2 m hm l hl) (ub m hm l hl)
    _ = _ := by ring


end GmCorrectedRadial196
