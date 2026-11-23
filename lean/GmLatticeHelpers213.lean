import GmActualFiveRows211
import GmMatrixNorm211
import GmOffDiagSym159
import Mathlib.Data.Real.Pi.Bounds
set_option autoImplicit false
open scoped BigOperators
namespace GmLatticeValues213
open GmOffDiagSym159 GmAffineEntrySumNorm1301

theorem lattice_radius (n : Fin 3 → ℤ) (hn : n ≠ 0) : 1 ≤ lam n := by
  have hex : ∃ j, n j ≠ 0 := by
    by_contra h
    apply hn
    ext j
    simpa using not_exists.mp h j
  obtain ⟨j, hj⟩ := hex
  have hz : (1 : ℝ) ≤ |(n j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  have hp : 1 ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hx : 1 ≤ |xi n j| := by
    rw [xi, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
    nlinarith
  have hsq : 1 ≤ (xi n j)^2 := by nlinarith [sq_abs (xi n j)]
  have hsum : (xi n j)^2 ≤ ∑ k : Fin 3, (xi n k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem mult_add (i : Fin 5) (X Y : M24) (n : Fin 3 → ℤ) (y : ℝ) :
    mult i (X+Y) n y = mult i X n y + mult i Y n y := by
  fin_cases i <;> simp [mult, smul_add, Matrix.mul_add]

theorem eta_zero (n : Fin 3 → ℤ) (j : Fin 3) :
    (fun k => xi n k + (if k = j then (0 : ℝ) else 0)) = xi n := by
  funext k
  simp

theorem J_zero (F : ℝ → M24) : J 0 F = F 0 :=
  GmActualFiveRows211.jet_zero F

set_option maxHeartbeats 800000 in
theorem block_values (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ b : Bool, (if b then s ≤ y else y ≤ s) →
      ∀ n : Fin 3 → ℤ, n ≠ 0 → ∀ i : Fin 5,
        N (mult i (if b then kPlusBlk n a y s else kMinusBlk n a y s) n y) ≤
          C * lam n * Real.exp (-(|y-s| * lam n)/2) := by
  obtain ⟨C, hC, h⟩ := GmActualFiveRows211.actual_five_rows_sixjet211 c hc hc2
  refine ⟨C, hC, ?_⟩
  intro a ha y s hy hy' hs hs' b hb n hn i
  have hh := (h a ha y s hy hy' hs hs' b hb (xi n) 0 (lattice_radius n hn) i).2 0 (by omega)
  simp only [J_zero, pow_zero, mul_one, ite_self, add_zero] at hh
  cases b <;>
    simpa only [J_zero, pow_zero, mul_one, ite_self, ite_true, Bool.false_eq_true, ite_false,
      add_zero, eta_zero, kPlusBlk, kMinusBlk, blk, mult, Hn, Tn, lam] using hh
end GmLatticeValues213
