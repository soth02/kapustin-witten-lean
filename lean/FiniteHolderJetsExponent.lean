import FiniteHolderJets

set_option autoImplicit false
noncomputable section
namespace KWFiniteHolderJets
open KWTargetPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem bounded_holder_exponent_mono {alpha beta : ℝ} (hb : 0≤beta) (hba : beta≤alpha)
    {f : Point → E} (h : BoundedHolder alpha f) : BoundedHolder beta f := by
  obtain ⟨A,M,hA,hM,hbound,hholder⟩ := h
  refine ⟨A,M+2*A,hA,by positivity,hbound,?_⟩
  intro x y
  by_cases hs : ‖x-y‖≤1
  · have hp : ‖x-y‖^alpha≤‖x-y‖^beta :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hs hb hba
    exact (hholder x y).trans ((mul_le_mul_of_nonneg_left hp hM).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · have hp : (1:ℝ)≤‖x-y‖^beta := Real.one_le_rpow (not_le.mp hs).le hb
    calc
      _ ≤ ‖f x‖+‖f y‖ := norm_sub_le _ _
      _ ≤ 2*A := by linarith [hbound x,hbound y]
      _ ≤ (2*A)*‖x-y‖^beta := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem jets_exponent_mono {alpha beta : ℝ} (hb : 0≤beta) (hba : beta≤alpha)
    (n : ℕ) {f : Point → E} (h : FiniteHolderJets alpha n f) :
    FiniteHolderJets beta n f := by
  induction n generalizing f with
  | zero => exact ⟨h.1,bounded_holder_exponent_mono hb hba h.2⟩
  | succ n ih => exact ⟨h.1,bounded_holder_exponent_mono hb hba h.2.1,fun i => ih (h.2.2 i)⟩

end KWFiniteHolderJets
