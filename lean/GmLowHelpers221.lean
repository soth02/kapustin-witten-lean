import GmLatticeValues213
import GmZeroMode212
import GmOffDiagOverlap159
open scoped BigOperators
set_option autoImplicit false
namespace GmLowSixDiff221
open GmOffDiagSym159 GmOffDiagOverlap159

theorem lam_box (n : Fin 3 → ℤ) (hn : ∀ l : Fin 3, |(n l : ℝ)| ≤ 18) :
    lam n ≤ 18 * Real.pi := by
  have hp := Real.pi_pos
  have hx (l : Fin 3) : |xi n l| ≤ 6 * Real.pi := by
    rw [xi, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
    nlinarith [hn l]
  have hs (l : Fin 3) : (xi n l)^2 ≤ (6 * Real.pi)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr (hx l))
      (add_nonneg (abs_nonneg (xi n l)) (by positivity : 0 ≤ 6 * Real.pi))
    nlinarith [sq_abs (xi n l)]
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · dsimp only [lam]
    rw [Fin.sum_univ_three]
    nlinarith [hs 0, hs 1, hs 2, sq_nonneg Real.pi]

theorem diff_box {E : Type*} [NormedAddCommGroup E]
    (j : Fin 3) (f : (Fin 3 → ℤ) → E) (R M : ℝ)
    (hf : ∀ n : Fin 3 → ℤ, (∀ l, |(n l : ℝ)| ≤ R) → ‖f n‖ ≤ M) :
    ∀ k : ℕ, ∀ n : Fin 3 → ℤ,
      (∀ l, |(n l : ℝ)| ≤ R - k) →
      ‖Nat.iterate (diff j) k f n‖ ≤ 2^k * M := by
  intro k
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    intro n hn
    have hbase : ∀ l, |(n l : ℝ)| ≤ R - k := by
      intro l
      have := hn l
      push_cast at this
      linarith
    have hshift : ∀ l, |((n + ej j) l : ℝ)| ≤ R - k := by
      intro l
      have he : |(ej j l : ℝ)| ≤ 1 := by
        by_cases h : l = j
        · subst l; simp [ej]
        · simp [ej, Pi.single_apply, h, Ne.symm h]
      have ha := abs_add (n l : ℝ) (ej j l : ℝ)
      have hb := hn l
      simp only [Pi.add_apply, Int.cast_add]
      push_cast at hb
      linarith
    rw [Function.iterate_succ_apply']
    exact (norm_sub_le _ _).trans (by
      have h1 := ih n hbase
      have h2 := ih (n + ej j) hshift
      rw [pow_succ]
      linarith)

noncomputable local instance : NormedAddCommGroup M24 := Matrix.linftyOpNormedAddCommGroup

theorem samples (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ (i : Fin 5) (y s : ℝ),
      c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ n : Fin 3 → ℤ, (∀ l, |(n l : ℝ)| ≤ 18) →
        ‖mult i (if s ≤ y then kPlus n y s else kMinus n y s) n y‖ ≤ M := by
  obtain ⟨C, hC, h⟩ := GmLatticeValues213.nonzero_lattice_rows213 c hc hc2
  let Z := (1 + GmAffineEntrySumNorm1301.N Ac) * GmZeroMode212.E
  have hA := GmAffineEntrySumNorm1301.N_nonneg Ac
  have hZ : 0 ≤ Z := mul_nonneg (by linarith) GmZeroMode212.E_nonneg
  refine ⟨1 + Z + 18 * Real.pi * C, by positivity, ?_⟩
  intro i y s hy hy' hs hs' n hn
  have hb : (if decide (s ≤ y) then s ≤ y else y ≤ s) := by
    by_cases hsy : s ≤ y <;> simp [hsy] <;> linarith
  by_cases hz : n = 0
  · subst n
    have h0 := (GmZeroMode212.zero_mode_rows212 (decide (s ≤ y)) i y s
      (lt_of_lt_of_le hc hy) (lt_of_lt_of_le hc hs) hb).2.1
    simp only [decide_eq_true_eq] at h0
    change _ ≤ Z at h0
    have hle : Z ≤ 1 + Z + 18 * Real.pi * C := by
      have hpos : 0 < 18 * Real.pi * C := by positivity
      linarith
    exact h0.trans hle
  · have h1 := (h n hz y s hy hy' hs hs' (decide (s ≤ y)) hb i).2.1
    simp only [decide_eq_true_eq] at h1
    have hl : 0 ≤ lam n := Real.sqrt_nonneg _
    have he : Real.exp (-(|y-s| * lam n)/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (abs_nonneg (y-s)) hl])
    have h2 := mul_le_mul_of_nonneg_left he (mul_nonneg (le_of_lt hC) hl)
    have h3 := mul_le_mul_of_nonneg_left (lam_box n hn) (le_of_lt hC)
    nlinarith
end GmLowSixDiff221
