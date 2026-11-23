import Gain505
set_option autoImplicit false
noncomputable section
namespace KWE2505
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff Topology

-- Only the order-two instance of the second accepted calculus clause remains.
noncomputable def RhsTwo505 : Prop :=
  ∀ u : Point → ℝ,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace →
    LocalCH 2 u → LocalCH 2 (rhs u)

theorem rhsTwo_of_holder (h : HolderCalculus491) : RhsTwo505 := h.2 2

theorem bootstrap_r2 (hc : E2c491) (hd : E2d491) (h2 : RhsTwo505)
    {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : ContDiffOn ℝ 2 u scalarHalfSpace)
    (heq : ∀ p ∈ scalarHalfSpace, residual u p = 0) :
    ∀ n : ℕ, LocalCH (n+4) u := by
  have hu2 : LocalCH 2 u := hc u (rhs u) hu (equation_rhs heq) (c2_localCH0 (rhs_C2 hQ hu))
  intro n
  induction n with
  | zero => exact hd 2 (by omega) u (rhs u) hu (equation_rhs heq) (h2 u hQ hu2)
  | succ n ih =>
    have hh : LocalCH (n+3) (rhs u) := rhs_gain_one hQ ih
    have hh' := hd (n+3) (by omega) u (rhs u) hu (equation_rhs heq) hh
    convert hh' using 1 <;> omega

theorem e2Lean_of_E2cd_r2 (hc : E2c491) (hd : E2d491) (h2 : RhsTwo505) : E2Lean := by
  intro u hQ hu heq
  apply contDiffOn_infty.mpr
  intro n
  exact (localCH_contDiffOn (bootstrap_r2 hc hd h2 hQ hu heq n)).of_le
    (by exact_mod_cast (show n ≤ n+4 by omega))

theorem scalarData_of_E1cd_r2 (h1 : E1Lean) (hc : E2c491) (hd : E2d491) (h2 : RhsTwo505) :
    ∃ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d ∧ ScalarData d :=
  scalarData_of_E12 h1 (e2Lean_of_E2cd_r2 hc hd h2)
end KWE2505
