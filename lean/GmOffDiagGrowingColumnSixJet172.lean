import GrowingProfiles172
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmOffDiagGrowingColumnSixJet172

theorem growing_column_sixjet172 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ F : ℝ → ℝ, (F = GmOffDiagSym159.Rp a ∨ F = GmOffDiagSym159.Rm a) →
      ∀ y : ℝ, c ≤ y → y ≤ 4 - c →
        (∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6 (fun t : ℝ => F (t * y)) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          |iteratedDeriv m (fun t : ℝ => F (t * y)) l| ≤ C * Real.exp (l * y) := by
  intro c hc hc2
  obtain ⟨A,hA,hAs,hAb⟩ := envelope_sinh c hc
  obtain ⟨B,hB,hBs,hBb⟩ := envelope_middle c hc
  obtain ⟨D,hD,hDs,hDb⟩ := envelope_last c hc
  refine ⟨A+B+D, by positivity, ?_⟩
  intro a ha F hF y hy hy'
  have hs : ∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6 (fun t => Real.sinh (t*y)) l :=
    fun l hl => hAs y hy hy' 6 l (by linarith)
  have ht : ∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6
      (fun t => Real.cosh (t*y)-Real.sinh (t*y)/(t*y)) l :=
    fun l hl => hBs y hy hy' 6 l (by linarith)
  have hu : ∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6
      (fun t => Real.sinh (t*y)-3*Real.cosh (t*y)/(t*y)+3*Real.sinh (t*y)/(t*y)^2) l :=
    fun l hl => hDs y hy hy' 6 l (by linarith)
  have hbA (m : ℕ) (hm : m ≤ 6) (l : ℝ) (hl : 1 ≤ l) := hAb y hy hy' m hm l hl
  have hbB (m : ℕ) (hm : m ≤ 6) (l : ℝ) (hl : 1 ≤ l) := hBb y hy hy' m hm l hl
  have hbD (m : ℕ) (hm : m ≤ 6) (l : ℝ) (hl : 1 ≤ l) := hDb y hy hy' m hm l hl
  rcases ha with rfl|rfl <;> rcases hF with rfl|rfl
  · refine ⟨by simpa [GmOffDiagSym159.Rp] using hs, ?_⟩
    intro m hm l hl
    simpa [GmOffDiagSym159.Rp] using
      (hbA m hm l hl).trans (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+B+D) (Real.exp_pos _).le)
  · refine ⟨by simpa [GmOffDiagSym159.Rm] using ht, ?_⟩
    intro m hm l hl
    simpa [GmOffDiagSym159.Rm] using
      (hbB m hm l hl).trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ A+B+D) (Real.exp_pos _).le)
  · refine ⟨by simpa [GmOffDiagSym159.Rp] using ht, ?_⟩
    intro m hm l hl
    simpa [GmOffDiagSym159.Rp] using
      (hbB m hm l hl).trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ A+B+D) (Real.exp_pos _).le)
  · refine ⟨by simpa [GmOffDiagSym159.Rm] using hu, ?_⟩
    intro m hm l hl
    simpa [GmOffDiagSym159.Rm] using
      (hbD m hm l hl).trans (mul_le_mul_of_nonneg_right (by linarith : D ≤ A+B+D) (Real.exp_pos _).le)

end GmOffDiagGrowingColumnSixJet172
