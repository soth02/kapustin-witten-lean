import ReciprocalSixJetTheorem1242
import Mathlib.Analysis.Calculus.ContDiff.Bounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmOffDiagUpperCoefficientSixJet169
open GmOffDiagRadialDenominator160 GmOffDiagDenominatorSixJet166
open GmOffDiagReciprocalSixJet1242

theorem q_one_global (x : ℝ) : q 1 x = u x * (d 1 x)⁻¹ := by
  unfold q
  rw [Vp_one, factor_one, exp_neg_four_fac,
    mul_div_mul_left _ _ (Real.exp_ne_zero (4*x))]
  rfl

theorem q_two_global (x : ℝ) : q 2 x = (u x * (1+t x)) * (d 2 x)⁻¹ := by
  unfold q
  rw [Vp_two, factor_two, exp_neg_four_fac]
  rw [show (1 + 1/(4*x)) * (Real.exp (4*x) * Real.exp (-8*x)) =
    Real.exp (4*x) * (Real.exp (-8*x) * (1+1/(4*x))) by ring,
    mul_div_mul_left _ _ (Real.exp_ne_zero (4*x))]
  rfl

theorem q_one_first (x : ℝ) (hx : x ∈ regularSet 1) :
    deriv (q 1) x = deriv u x * (d 1 x)⁻¹ +
      u x * deriv (fun y => (d 1 y)⁻¹) x := by
  have he : q 1 = fun y => u y * (d 1 y)⁻¹ := funext q_one_global
  rw [he]
  exact (((u_smooth 1 x).differentiableAt (by norm_num)).hasDerivAt.mul
    (((d_smooth 1 1 x hx.1).inv hx.2).differentiableAt (by norm_num)).hasDerivAt).deriv

theorem product_bound {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ k : ℕ, ContDiffOn ℝ k f s) (hg : ∀ k : ℕ, ContDiffOn ℝ k g s)
    (n : ℕ) (x : ℝ) (hxs : x ∈ s) (A B : ℝ)
    (hA : ∀ k ≤ n, |iteratedDeriv k f x| ≤ A)
    (hB : ∀ k ≤ n, |iteratedDeriv k g x| ≤ B) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤ K n * (A*B) := by
  have hu : UniqueDiffOn ℝ s := hs.uniqueDiffOn
  have hb := norm_iteratedFDerivWithin_mul_le (hf n) (hg n) hu hxs (n := n) le_rfl
  have hfx (k : ℕ) := (hf k).contDiffAt (hs.mem_nhds hxs)
  have hgx (k : ℕ) := (hg k).contDiffAt (hs.mem_nhds hxs)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hfx n).mul (hgx n)) hxs,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  have heF (k : ℕ) : ‖iteratedFDerivWithin ℝ k f s x‖ = |iteratedDeriv k f x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hfx k) hxs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have heG (k : ℕ) : ‖iteratedFDerivWithin ℝ k g s x‖ = |iteratedDeriv k g x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hgx k) hxs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  simp only [heF, heG] at hb
  apply hb.trans
  unfold K
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hp := mul_le_mul (hA i hi') (hB (n-i) (Nat.sub_le _ _))
    (abs_nonneg _) ((abs_nonneg _).trans (hA i hi'))
  calc
    _ = (n.choose i : ℝ) * (|iteratedDeriv i f x| * |iteratedDeriv (n-i) g x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem h_smooth (k : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun y => 1+t y) x := contDiffAt_const.add (t_smooth k x hx)

theorem h_bound (m : ℕ) (hm : m ≤ 6) (x : ℝ) (hx : 1 ≤ x) :
    |iteratedDeriv m (fun y => 1+t y) x| ≤ 181 := by
  by_cases hz : m=0
  · subst m
    simp only [iteratedDeriv_zero]
    have ht := t_bounds x hx
    rw [abs_of_nonneg (by unfold t; linarith : 0 ≤ 1+t x)]
    unfold t
    linarith
  · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hz)]
    apply (t_jet_bound m x hx).trans
    have hc : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Nat.factorial]

end GmOffDiagUpperCoefficientSixJet169
