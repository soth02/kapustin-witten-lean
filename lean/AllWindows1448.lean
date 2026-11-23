import BranchShell1439
import CollarShell1427

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace Input2HalfIntegerShell434

theorem branch_shell_all_windows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w g : ℝ → E} {lam d G M : ℝ}
    (hlam : 1 / 2 ≤ lam ∨ lam ≤ -(1 / 2)) (hd : 0 < d) (hG : 0 ≤ G)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w ((lam / s) • w s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2)
    (hM : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖w s‖ ^ 2) ≤ M) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε/2)..ε, ‖w s‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  rcases hlam with hp | hn
  · exact Input2BranchShell420.branch_shell_tendsto_zero (Or.inl hp) hd hG hg hw he hM
  · rcases lt_or_eq_of_le hn with hn | hn
    · have hc : ContinuousOn w (Ioc 0 d) :=
        fun s hs => (hw s hs).continuousAt.continuousWithinAt
      exact CollarGlue1417.shell_average_tendsto_zero hd hc
        (KWDecayNeg.square_root_decay lam d G M w g hn hd hG hw hg he hM)
    · exact Input2BranchShell420.branch_shell_tendsto_zero (Or.inr hn) hd hG hg hw he hM

theorem half_integer_branch_shell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w g : ℝ → E} (m : ℤ) {d G M : ℝ} (hd : 0 < d) (hG : 0 ≤ G)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w ((((m : ℝ) + 1 / 2) / s) • w s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2)
    (hM : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖w s‖ ^ 2) ≤ M) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε/2)..ε, ‖w s‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  apply branch_shell_all_windows (hd := hd) (hG := hG) (hg := hg) (hw := hw) (he := he) (hM := hM)
  by_cases hm : 0 ≤ m
  · left
    have h : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · right
    have h : m ≤ -1 := by omega
    have h' : (m : ℝ) ≤ -1 := by exact_mod_cast h
    linarith

end Input2HalfIntegerShell434
