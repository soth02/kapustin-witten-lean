import Input3ScaledValueBlocks

open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3CollarMatrix
set_option autoImplicit false
noncomputable section
namespace Input3UniformNearSymbol

/-- One value-block envelope for the full corrected symbol. Both boundary
limits, every nonzero frequency, and the actual zero mode share this constant. -/
theorem value_envelope :
    ∃ C : ℝ, 0<C ∧ ∀ y s : ℝ, 0<y → y≤4 → 0<s → s≤4 → ∀ n : Lattice,
      N (if s≤y then kPlus n y s else kMinus n y s) ≤ C*Real.exp (-|y-s| *lam n) := by
  let P := Psize 1+Psize 2
  let C := 1 + 22*P + GmZeroMode212.E
  have hp : 0 ≤ P := add_nonneg (ps_nonneg _) (ps_nonneg _)
  have hE := GmZeroMode212.E_nonneg
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro y s hy hy4 hs hs4 n
  by_cases hn : n=0
  · subst n
    have h := Input3LowRows.zero_size y s hy hs
    have hr : min y s/max y s ≤ 1 := (div_le_one (hy.trans_le (le_max_left ..))).mpr
      ((min_le_left y s).trans (le_max_left ..))
    simp only [show lam 0 = 0 by simp [lam,xi],mul_zero,Real.exp_zero,mul_one]
    exact h.trans ((mul_le_of_le_one_left hE hr).trans (by dsimp [C]; linarith))
  have hm : 22*Real.exp (-|y-s| *lam n)*P ≤ C*Real.exp (-|y-s| *lam n) := by
    dsimp only [C]; nlinarith [mul_nonneg hE (Real.exp_pos (-|y-s| *lam n)).le,Real.exp_pos (-|y-s| *lam n)]
  apply le_trans _ hm
  by_cases h : s≤y
  · rw [if_pos h,abs_of_nonneg (sub_nonneg.mpr h),kPlus,if_neg hn]
    refine (N_add _ _).trans ?_
    simpa only [P,mul_add] using add_le_add
      (lower n hn 1 (Or.inl rfl) y s hs h hy4) (lower n hn 2 (Or.inr rfl) y s hs h hy4)
  · have hs' := (lt_of_not_ge h).le
    rw [if_neg h,abs_of_nonpos (sub_nonpos.mpr hs'),neg_sub,kMinus,if_neg hn]
    refine (N_add _ _).trans ?_
    simpa only [P,mul_add] using add_le_add
      (upper n hn 1 (Or.inl rfl) y s hy hs' hs4) (upper n hn 2 (Or.inr rfl) y s hy hs' hs4)

theorem rows :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → ∀ n : Lattice,
      N (coeff i y s n) ≤ C*(1+lam n*y)*Real.exp (-|y-s| *lam n) := by
  obtain ⟨D,hD,h⟩ := value_envelope
  refine ⟨rowSize*D,mul_pos row_pos hD,?_⟩
  intro i y s hy hy4 hs hs4 n
  have hrow := Input3UniformCollarRow.scaled_row i (if s≤y then kPlus n y s else kMinus n y s) n y hy.le
  apply hrow.trans
  apply (mul_le_mul_of_nonneg_left (h y s hy hy4 hs hs4 n) (mul_nonneg row_pos.le
    (show 0 ≤ 1+lam n*y from add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) hy.le)))).trans_eq
  ring

end Input3UniformNearSymbol
