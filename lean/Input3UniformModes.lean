import Input3SeparatedKernel
import GmLatticeValues213
import GmZeroMode212

open scoped BigOperators
open Input3SeparatedKernel GmOffDiagSym159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section

namespace Input3UniformModes

theorem lambda_le (n : Lattice) : lam n ≤ Real.pi / 3 * ∑ j : Fin 3, |(n j : ℝ)| := by
  have h : lam n ≤ ∑ j : Fin 3, |xi n j| := by
    apply (Real.sqrt_le_iff).2
    refine ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 3 => |xi n j|)
        (fun j _ => abs_nonneg _))
  simpa only [xi, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3), Finset.mul_sum] using h

theorem entry_le (X : M24) (k l : Fin 24) : ‖X k l‖ ≤ N X := by
  apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (X k j)) (Finset.mem_univ l))
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun v _ => norm_nonneg (X j v))) (Finset.mem_univ k)

private theorem nonnegative_exp_exponent (n : Lattice) (y s : ℝ) :
    Real.exp (-(|y-s| * lam n)/2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))) (by norm_num))

/-- One majorant for every row and all modes, valid through the height diagonal. -/
theorem matrix_envelope (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 5) (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ n : Lattice, N (coeff i y s n) ≤
        C * (1 + ∑ j : Fin 3, |(n j : ℝ)|) * Real.exp (-(|y-s| * lam n)/2) := by
  obtain ⟨D, hD, hhigh⟩ := GmLatticeValues213.nonzero_lattice_rows213 c hc hc2
  let Z := (1 + N Ac) * GmZeroMode212.E
  have hZ : 0 ≤ Z := mul_nonneg (by linarith [N_nonneg Ac]) GmZeroMode212.E_nonneg
  let C := 1 + Z + D * (Real.pi/3)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro i y s hy hy4 hs hs4 n
  by_cases hn : n=0
  · subst n
    have hz : N (coeff i y s 0) ≤ Z := by
      by_cases hb : s ≤ y
      · simpa [coeff, hb, Z, GmZeroMode212.E] using
          (GmZeroMode212.zero_mode_rows212 true i y s (hc.trans_le hy) (hc.trans_le hs) hb).1
      · simpa [coeff, hb, Z, GmZeroMode212.E] using
          (GmZeroMode212.zero_mode_rows212 false i y s (hc.trans_le hy) (hc.trans_le hs) (le_of_not_ge hb)).1
    have hzC : Z ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, mul_pos hD Real.pi_pos]
    simpa [lam, xi] using hz.trans hzC
  · have hb : N (coeff i y s n) ≤ D * lam n * Real.exp (-(|y-s| * lam n)/2) := by
      by_cases hb : s ≤ y
      · simpa [coeff, hb] using (hhigh n hn y s hy hy4 hs hs4 true hb i).1
      · simpa [coeff, hb] using (hhigh n hn y s hy hy4 hs hs4 false (le_of_not_ge hb) i).1
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hdC : D * (Real.pi/3) ≤ C := by dsimp [C]; linarith
    have hw := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => abs_nonneg (n j : ℝ))
    calc
      _ ≤ D * (Real.pi/3 * ∑ j : Fin 3, |(n j : ℝ)|) :=
        mul_le_mul_of_nonneg_left (lambda_le n) hD.le
      _ = (D * (Real.pi/3)) * ∑ j : Fin 3, |(n j : ℝ)| := by ring
      _ ≤ C * ∑ j : Fin 3, |(n j : ℝ)| := mul_le_mul_of_nonneg_right hdC hw
      _ ≤ _ := by linarith

theorem entry_growth (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 5) (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ (n : Lattice) (k l : Fin 24),
        ‖coeff i y s n k l‖ ≤ C * (1 + ∑ j : Fin 3, |(n j : ℝ)|) := by
  obtain ⟨C, hC, h⟩ := matrix_envelope c hc hc2
  refine ⟨C, hC, ?_⟩
  intro i y s hy hy4 hs hs4 n k l
  exact (entry_le _ k l).trans ((h i y s hy hy4 hs hs4 n).trans
    (mul_le_of_le_one_right (by positivity) (nonnegative_exp_exponent n y s)))

end Input3UniformModes
