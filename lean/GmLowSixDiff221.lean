import GmLowHelpers221
import GmZeroMode212
import GmOffDiagOverlap159
open scoped BigOperators
set_option autoImplicit false
namespace GmLowSixDiff221
open GmOffDiagSym159 GmOffDiagOverlap159

theorem low_box_sixth_rows221 :
    ∀ c : ℝ, 0 < c → c < 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          ∀ n : Fin 3 → ℤ, (∀ l : Fin 3, |(n l : ℝ)| ≤ 12) →
            letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
              Matrix.linftyOpNormedAddCommGroup;
            ‖Nat.iterate (diff j) 6
                (fun m : Fin 3 → ℤ =>
                  mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y) n‖ ≤
              C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ) := by
  intro c hc hc2
  obtain ⟨M, hM, h⟩ := samples c hc hc2
  refine ⟨64 * M * 37^5, by positivity, ?_⟩
  intro i j y s hy hy' hs hs' n hn
  letI : NormedAddCommGroup M24 := Matrix.linftyOpNormedAddCommGroup
  have hd := diff_box j
    (fun m => mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y)
    18 M (fun m hm => h i y s hy hy' hs hs' m hm) 6 n
    (by norm_num; exact hn)
  norm_num only [show (2 : ℝ)^6 = 64 by norm_num] at hd
  let w : ℝ := 1 + ∑ l : Fin 3, |(n l : ℝ)|
  have hw : 0 < w := by dsimp [w]; positivity
  have hw37 : w ≤ 37 := by
    dsimp [w]
    rw [Fin.sum_univ_three]
    linarith [hn 0, hn 1, hn 2]
  have hp : w^5 ≤ (37 : ℝ)^5 := pow_le_pow_left₀ (le_of_lt hw) hw37 5
  have hinv : (1 : ℝ) ≤ 37^5 * w^(-5 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]
    exact (le_mul_inv_iff₀ (pow_pos hw 5)).2 (by simpa using hp)
  have hm : 0 ≤ 64 * M := by positivity
  have hh := mul_le_mul_of_nonneg_left hinv hm
  change _ ≤ 64 * M * 37^5 * w^(-5 : ℤ)
  exact hd.trans (by nlinarith)


end GmLowSixDiff221
