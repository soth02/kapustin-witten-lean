import GmLowSixDiff221
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmLatticeJoin263
theorem all_lattice_sixth263
    (hhigh : ∀ c : ℝ, 0 < c → c < 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          ∀ n : Fin 3 → ℤ, (∃ l : Fin 3, 12 < |(n l : ℝ)|) →
            letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
              Matrix.linftyOpNormedAddCommGroup;
            ‖Nat.iterate (diff j) 6
                (fun m : Fin 3 → ℤ =>
                  mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y) n‖ ≤
              C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ)) :
    ∀ c : ℝ, 0 < c → c < 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          ∀ n : Fin 3 → ℤ,
            letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
              Matrix.linftyOpNormedAddCommGroup;
            ‖Nat.iterate (diff j) 6
                (fun m : Fin 3 → ℤ =>
                  mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y) n‖ ≤
              C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ) := by
  intro c hc hc2
  obtain ⟨C1, hC1, hlow⟩ := GmLowSixDiff221.low_box_sixth_rows221 c hc hc2
  obtain ⟨C2, hC2, hhi⟩ := hhigh c hc hc2
  refine ⟨C1 + C2, add_pos hC1 hC2, ?_⟩
  intro i j y s hy hy' hs hs' n
  letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
    Matrix.linftyOpNormedAddCommGroup
  have hw : 0 ≤ (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ) := by positivity
  by_cases hbox : ∀ l : Fin 3, |(n l : ℝ)| ≤ 12
  · exact (hlow i j y s hy hy' hs hs' n hbox).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2.le) hw)
  · have hn : ∃ l : Fin 3, 12 < |(n l : ℝ)| := by
      push_neg at hbox
      exact hbox
    exact (hhi i j y s hy hy' hs hs' n hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1.le) hw)
end GmLatticeJoin263
