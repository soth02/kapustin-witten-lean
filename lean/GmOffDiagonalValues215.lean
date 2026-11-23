import GmLatticeValues213
import GmZeroMode212
open scoped BigOperators
set_option autoImplicit false
namespace GmOffDiagonalValues215
open GmOffDiagSym159 GmAffineEntrySumNorm1301

theorem coordinate_le (n : Fin 3 → ℤ) (j : Fin 3) : |xi n j| ≤ lam n := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)

theorem frequency_le (n : Fin 3 → ℤ) :
    Real.pi / 3 * (∑ j : Fin 3, |(n j : ℝ)|) ≤ 3 * lam n := by
  have h (j : Fin 3) := coordinate_le n j
  simp only [xi, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)] at h
  simp only [Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2]

theorem absorption (a L : ℝ) (ha : 0 < a) (_hL : 0 ≤ L) :
    L * Real.exp (-a*L/2) ≤ (4/a) * Real.exp (-a*L/4) := by
  have ht := Real.add_one_le_exp (a*L/4)
  have h : a*L/4 ≤ Real.exp (a*L/4) := by linarith
  have he := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos (-a*L/2)))
  rw [← Real.exp_add] at he
  have hex : a*L/4 + (-a*L/2) = -a*L/4 := by ring
  rw [hex] at he
  apply (mul_le_mul_left ha).mp
  calc
    a * (L * Real.exp (-a*L/2)) ≤ 4 * Real.exp (-a*L/4) := by nlinarith
    _ = a * ((4/a) * Real.exp (-a*L/4)) := by field_simp

theorem all_lattice_offdiag_rows215 :
    ∀ c h0 : ℝ, 0 < c → c < 2 → 0 < h0 →
      ∃ D κ : ℝ, 0 < D ∧ 0 < κ ∧
        ∀ i : Fin 5, ∀ y s : ℝ,
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          h0 ≤ |y - s| → ∀ n : Fin 3 → ℤ,
            let K := if s ≤ y then kPlus n y s else kMinus n y s
            let X := mult i K n y
            let B := D * Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|)
            N X ≤ B ∧
              (letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
                Matrix.linftyOpNormedAddCommGroup;
                ‖X‖ ≤ B) ∧
              (letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℝ) :=
                Matrix.linftyOpNormedAddCommGroup;
                ‖X.map Complex.re‖ ≤ B) := by
  intro c h0 hc hc2 hh
  obtain ⟨C, hC, hbound⟩ := GmLatticeValues213.nonzero_lattice_rows213 c hc hc2
  let Z := (1 + N Ac) * GmZeroMode212.E
  let D := 1 + Z + 4*C/h0
  let κ := h0 * Real.pi / 36
  have hZ : 0 ≤ Z := mul_nonneg (by linarith [N_nonneg Ac]) GmZeroMode212.E_nonneg
  have hD : 0 < D := by dsimp [D]; positivity
  have hk : 0 < κ := by dsimp [κ]; positivity
  refine ⟨D, κ, hD, hk, ?_⟩
  intro i y s hy hy' hs hs' hsep n
  dsimp only
  have hN : N (mult i (if s ≤ y then kPlus n y s else kMinus n y s) n y) ≤
      D * Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|) := by
    by_cases hn : n = 0
    · subst n
      have hz : N (mult i (if s ≤ y then kPlus 0 y s else kMinus 0 y s) 0 y) ≤ Z := by
        by_cases hb : s ≤ y
        · simpa [hb, Z, GmZeroMode212.E] using
            (GmZeroMode212.zero_mode_rows212 true i y s (lt_of_lt_of_le hc hy)
              (lt_of_lt_of_le hc hs) hb).1
        · simpa [hb, Z, GmZeroMode212.E] using
            (GmZeroMode212.zero_mode_rows212 false i y s (lt_of_lt_of_le hc hy)
              (lt_of_lt_of_le hc hs) (le_of_lt (lt_of_not_ge hb))).1
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero,
        mul_zero, Real.exp_zero, mul_one]
      exact hz.trans (by
        dsimp [D]
        have hp : 0 < 4*C/h0 := by positivity
        linarith)
    · have hL : 0 ≤ lam n := Real.sqrt_nonneg _
      have hv : N (mult i (if s ≤ y then kPlus n y s else kMinus n y s) n y) ≤
          C * lam n * Real.exp (-(|y-s| * lam n)/2) := by
        by_cases hb : s ≤ y
        · simpa [hb] using (hbound n hn y s hy hy' hs hs' true hb i).1
        · simpa [hb] using (hbound n hn y s hy hy' hs hs' false
            (le_of_lt (lt_of_not_ge hb)) i).1
      have hfreq := frequency_le n
      have hexp : Real.exp (-h0 * lam n / 4) ≤
          Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|) := by
        apply Real.exp_le_exp.mpr
        dsimp [κ]
        nlinarith
      calc
        _ ≤ C * lam n * Real.exp (-(|y-s| * lam n)/2) := hv
        _ ≤ C * (lam n * Real.exp (-h0 * lam n/2)) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt hC) hL)
          apply Real.exp_le_exp.mpr
          nlinarith
        _ ≤ C * ((4/h0) * Real.exp (-h0 * lam n/4)) :=
          mul_le_mul_of_nonneg_left (absorption h0 (lam n) hh hL) (le_of_lt hC)
        _ ≤ (4*C/h0) * Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|) := by
          have hcoef : 0 ≤ 4*C/h0 := by positivity
          have hstep := mul_le_mul_of_nonneg_left hexp hcoef
          convert hstep using 1 <;> ring
        _ ≤ D * Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          dsimp [D]
          linarith
  exact ⟨hN, (GmMatrixNorm211.complex_linfty_le_entrysum211 _).trans hN,
    (GmMatrixNorm211.real_part_linfty_le_entrysum211 _).trans hN⟩

end GmOffDiagonalValues215
