import Input3UniformTestSeries
import GmOffDiagOverlap159
import Mathlib.Data.Real.Pi.Bounds
open scoped BigOperators
open Input3SeparatedKernel Input3UniformModes GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3SecondDifference

theorem N_sub_le (X Y : M24) : N (X-Y) ≤ N X + N Y := by
  unfold N
  simp only [Matrix.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => norm_sub_le _ _))

theorem weight_step (n : Lattice) (j : Fin 3) : weight (n+ej j) ≤ weight n + 1 := by
  have h : ∀ k : Fin 3, |((n+ej j) k : ℝ)| ≤ |(n k : ℝ)| + (if k=j then 1 else 0) := by
    intro k
    by_cases hk : k=j
    · subst k
      simpa [ej,Pi.add_apply] using abs_add_le (n j : ℝ) 1
    · simp [ej,Pi.add_apply,Pi.single_apply,hk,Ne.symm hk]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  unfold weight
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
  linarith

theorem low (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ n : Lattice, (∀ l, |(n l : ℝ)| ≤ 12) →
      N ((diff j)^[2] (coeff i y s) n) ≤
        C * (weight n)⁻¹ * Real.exp (-(|y-s| * lam n)/4) := by
  obtain ⟨C,hC,henv⟩ := Input3UniformModes.matrix_envelope c hc hc2
  refine ⟨156*C*37*Real.exp 48, by positivity, ?_⟩
  intro i j y s hy hy' hs hs' n hn
  let f := coeff i y s
  have bound (m : Lattice) : N (f m) ≤ C * weight m := by
    have e : Real.exp (-(|y-s| * lam m)/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))) (by norm_num))
    exact (henv i y s hy hy' hs hs' m).trans (mul_le_of_le_one_right
      (mul_nonneg hC.le (weight_pos m).le) e)
  have hw : weight n ≤ 37 := by
    simp only [weight,Fin.sum_univ_three]
    linarith [hn 0,hn 1,hn 2]
  have hw1 := weight_step n j
  have hw2 := weight_step (n+ej j) j
  have hrough : N ((diff j)^[2] f n) ≤ 156*C := by
    change N ((f (n+ej j+ej j)-f (n+ej j))-(f (n+ej j)-f n)) ≤ _
    refine (N_sub_le _ _).trans ((add_le_add (N_sub_le _ _) (N_sub_le _ _)).trans ?_)
    have B (m : Lattice) (hm : weight m ≤ 39) : N (f m) ≤ C*39 :=
      (bound m).trans (mul_le_mul_of_nonneg_left hm hC.le)
    linarith [B n (by linarith), B (n+ej j) (by linarith), B (n+ej j+ej j) (by linarith)]
  refine hrough.trans ?_
  have hd : |y-s| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : lam n ≤ 48 := by
    have hsum : ∑ j : Fin 3, |(n j : ℝ)| ≤ 36 := by
      rw [Fin.sum_univ_three]; linarith [hn 0,hn 1,hn 2]
    have H := (lambda_le n).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    linarith [Real.pi_lt_four]
  have hprod := mul_le_mul hd hl (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
  have hE : 1 ≤ Real.exp 48 * Real.exp (-(|y-s| * lam n)/4) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.2 (by linarith)
  have hW : 1 ≤ 37*(weight n)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (weight_pos n)]
    simpa using hw
  calc
    156*C ≤ 156*C*((37*(weight n)⁻¹)*(Real.exp 48*Real.exp (-(|y-s| * lam n)/4))) := by
      apply le_mul_of_one_le_right (by positivity)
      simpa using mul_le_mul hW hE (by norm_num : (0:ℝ) ≤ 1) (by positivity)
    _ = _ := by ring

end Input3SecondDifference
