import FiniteHolderJetsAlgebra

/-! A finite-order bootstrap invariant made entirely of actual derivatives,
ContDiff regularity, and explicit global norm/Hölder inequalities. -/
set_option autoImplicit false
noncomputable section
namespace KWFiniteHolderJets
open KWTargetPerturbation KWTargetEnergy
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jetDerivative (f : Point → E) (i : Fin 4) (p : Point) : E :=
  fderiv ℝ f p (coordinateVector i)

def FiniteHolderJets (alpha : ℝ) : ℕ → (Point → E) → Prop
  | 0, f => ContDiff ℝ 0 f ∧ BoundedHolder alpha f
  | n+1, f => ContDiff ℝ (n+1) f ∧ BoundedHolder alpha f ∧
      ∀i : Fin 4, FiniteHolderJets alpha n (jetDerivative f i)

theorem jets_contDiff {alpha : ℝ} {n : ℕ} {f : Point → E}
    (h : FiniteHolderJets alpha n f) : ContDiff ℝ n f := by
  cases n <;> exact h.1

theorem jets_bounded_holder {alpha : ℝ} {n : ℕ} {f : Point → E}
    (h : FiniteHolderJets alpha n f) : BoundedHolder alpha f := by
  cases n with
  | zero => exact h.2
  | succ n => exact h.2.1

theorem jets_derivative {alpha : ℝ} {n : ℕ} {f : Point → E}
    (h : FiniteHolderJets alpha (n+1) f) (i : Fin 4) :
    FiniteHolderJets alpha n (jetDerivative f i) := h.2.2 i

theorem jets_order_succ {alpha : ℝ} (n : ℕ) {f : Point → E}
    (h : FiniteHolderJets alpha (n+1) f) : FiniteHolderJets alpha n f := by
  induction n generalizing f with
  | zero => exact ⟨h.1.of_le (by simp),h.2.1⟩
  | succ n ih =>
    exact ⟨h.1.of_le (by exact_mod_cast Nat.le_succ (n+1)),h.2.1,
      fun i => ih (h.2.2 i)⟩

theorem jets_order_mono {alpha : ℝ} {m n : ℕ} {f : Point → E}
    (hmn : m≤n) (h : FiniteHolderJets alpha n f) : FiniteHolderJets alpha m f := by
  induction n generalizing m with
  | zero =>
    have hm : m=0 := by omega
    subst m
    exact h
  | succ n ih =>
    by_cases hm : m=n+1
    · subst m; exact h
    · exact ih (by omega) (jets_order_succ n h)

theorem jet_derivative_contDiff {n : ℕ} {f : Point → E}
    (h : ContDiff ℝ (n+1) f) (i : Fin 4) : ContDiff ℝ n (jetDerivative f i) := by
  exact (h.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

theorem jet_derivative_compact {f : Point → E} (h : HasCompactSupport f) (i : Fin 4) :
    HasCompactSupport (jetDerivative f i) := h.fderiv_apply ℝ (coordinateVector i)

end KWFiniteHolderJets
