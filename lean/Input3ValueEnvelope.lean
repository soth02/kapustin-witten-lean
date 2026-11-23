import Input3UniformModes
import GmActualOrderedBlock207

open scoped BigOperators
open Input3SeparatedKernel GmOffDiagSym159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section

namespace Input3UniformModes

set_option maxHeartbeats 800000 in
theorem value_envelope (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ n : Lattice, N (coeff 0 y s n) ≤ C * Real.exp (-(|y-s| * lam n)/2) := by
  obtain ⟨D, hD, hb⟩ := GmActualOrderedBlock207.actual_ordered_block_sixjet207 c hc hc2
  let C := GmZeroMode212.E + 2*D
  have hE := GmZeroMode212.E_nonneg
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro y s hy hy4 hs hs4 n
  by_cases hn : n = 0
  · subst n
    have h : N (coeff 0 y s 0) ≤ GmZeroMode212.E := by
      by_cases ht : s ≤ y
      · simpa [coeff, mult, ht] using
          GmZeroMode212.kernel_bound true y s (hc.trans_le hy) (hc.trans_le hs) ht
      · simpa [coeff, mult, ht] using
          GmZeroMode212.kernel_bound false y s (hc.trans_le hy) (hc.trans_le hs) (le_of_not_ge ht)
    have he : GmZeroMode212.E ≤ C := by dsimp [C]; linarith
    simpa [lam, xi] using h.trans he
  · have block (a : ℕ) (ha : a=1 ∨ a=2) (b : Bool) (hside : if b then s ≤ y else y ≤ s) :
        N (if b then kPlusBlk n a y s else kMinusBlk n a y s) ≤ D * Real.exp (-(|y-s| * lam n)/2) := by
      have h := (hb a ha y s hy hy4 hs hs4 b hside (xi n) 0
        (GmLatticeValues213.lattice_radius n hn)).2 0 (by omega)
      cases b <;>
        simpa only [GmLatticeValues213.J_zero, pow_zero, mul_one, ite_self, ite_true,
          Bool.false_eq_true, ite_false, add_zero, GmLatticeValues213.eta_zero, kPlusBlk,
          kMinusBlk, blk, Hn, Tn, lam] using h
    let b := decide (s ≤ y)
    have hside : if b then s ≤ y else y ≤ s := by
      by_cases h : s ≤ y <;> simp [b, h, le_of_not_ge]
    have heq : coeff 0 y s n = (if b then kPlusBlk n 1 y s else kMinusBlk n 1 y s) +
        (if b then kPlusBlk n 2 y s else kMinusBlk n 2 y s) := by
      by_cases h : s ≤ y <;> simp [b, coeff, mult, h, kPlus, kMinus, hn]
    have hb1 := block 1 (Or.inl rfl) b hside
    have hb2 := block 2 (Or.inr rfl) b hside
    rw [heq]
    apply (N_add _ _).trans
    have hr := mul_nonneg hE (Real.exp_pos (-(|y-s| * lam n)/2)).le
    dsimp only [C]
    linarith

theorem value_entry_bound (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ (n : Lattice) (k l : Fin 24), ‖coeff 0 y s n k l‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := value_envelope c hc hc2
  refine ⟨C, hC, ?_⟩
  intro y s hy hy4 hs hs4 n k l
  refine (entry_le _ k l).trans ((h y s hy hy4 hs hs4 n).trans
    (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr ?_)))
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)

end Input3UniformModes
