import GmOffDiagUpperCorrectionSixJet172
import Mathlib.Data.Complex.Exponential
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmWeightedUpperCorrection180

noncomputable def B (c : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, (j.factorial : ℝ) * (c⁻¹) ^ j

theorem term_le_B (c : ℝ) (hc : 0 < c) (m : ℕ) (hm : m ≤ 6) :
    (m.factorial : ℝ) * (c⁻¹) ^ m ≤ B c := by
  unfold B
  exact Finset.single_le_sum (s := Finset.range 7)
    (f := fun j : ℕ => (j.factorial : ℝ) * (c⁻¹)^j)
    (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))

theorem B_pos (c : ℝ) (hc : 0 < c) : 0 < B c := by
  have h := term_le_B c hc 0 (by omega)
  norm_num at h
  linarith

theorem moment (c l d : ℝ) (hc : 0 < c) (hl : 0 ≤ l) (hd : 2*c ≤ d)
    (m : ℕ) :
    l^m * Real.exp (-(d*l)/2) ≤ (m.factorial : ℝ) * (c⁻¹)^m := by
  have h := Real.pow_div_factorial_le_exp (c*l) (mul_nonneg hc.le hl) m
  have hf : (0 : ℝ) < m.factorial := by positivity
  have hp : (c*l)^m ≤ Real.exp (c*l) * (m.factorial : ℝ) :=
    (div_le_iff₀ hf).mp h
  have hi := mul_le_mul_of_nonneg_right hp (show 0 ≤ (c⁻¹)^m by positivity)
  have heq : (c*l)^m * (c⁻¹)^m = l^m := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [heq] at hi
  have he : Real.exp (-(d*l)/2) ≤ Real.exp (-(c*l)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    l^m * Real.exp (-(d*l)/2) ≤ l^m * Real.exp (-(c*l)) :=
      mul_le_mul_of_nonneg_left he (pow_nonneg hl m)
    _ ≤ (Real.exp (c*l) * (m.factorial : ℝ) * (c⁻¹)^m) * Real.exp (-(c*l)) :=
      mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * (c⁻¹)^m := by
      rw [Real.exp_neg]
      field_simp
      <;> ring

theorem weighted_upper_correction_sixjet180 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ F G : ℝ → ℝ,
        (F = GmOffDiagSym159.Rp a ∨ F = GmOffDiagSym159.Rm a) →
        (G = GmOffDiagSym159.Rp a ∨ G = GmOffDiagSym159.Rm a) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
        (∀ l : ℝ, 1 ≤ l →
          ContDiffAt ℝ 6
            (fun t : ℝ => F (t * y) * G (t * s) * GmOffDiagSym159.qa a t) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          l ^ m * |iteratedDeriv m
            (fun t : ℝ => F (t * y) * G (t * s) * GmOffDiagSym159.qa a t) l| ≤
              C * Real.exp (-((8 - y - s) * l) / 2) := by
  intro c hc hc2
  obtain ⟨C0, hC0, h0⟩ := GmOffDiagUpperCorrectionSixJet172.upper_correction_sixjet172 c hc hc2
  refine ⟨C0 * B c, mul_pos hC0 (B_pos c hc), ?_⟩
  intro a ha F G hF hG y s hy hy' hs hs'
  obtain ⟨hsm, hb⟩ := h0 a ha F G hF hG y s hy hy' hs hs'
  refine ⟨hsm, ?_⟩
  intro m hm l hl
  have hl0 : 0 ≤ l := by linarith
  have hd : 2*c ≤ 8-y-s := by linarith
  have hw := (moment c l (8-y-s) hc hl0 hd m).trans (term_le_B c hc m hm)
  have hex : Real.exp (-((8-y-s)*l)) =
      Real.exp (-((8-y-s)*l)/2) * Real.exp (-((8-y-s)*l)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ l^m * (C0 * Real.exp (-((8-y-s)*l))) :=
      mul_le_mul_of_nonneg_left (hb m hm l hl) (pow_nonneg hl0 m)
    _ = C0 * (l^m * Real.exp (-((8-y-s)*l)/2)) * Real.exp (-((8-y-s)*l)/2) := by
      rw [hex]
      ring
    _ ≤ C0 * B c * Real.exp (-((8-y-s)*l)/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC0.le) (Real.exp_pos _).le

end GmWeightedUpperCorrection180
