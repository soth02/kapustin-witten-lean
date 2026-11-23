import Estimate
import Consumer1436
import LogShell1436
import SmallEndpoint1436
import CriticalNeg1436
import CollarGlue1417

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace Input2BranchShell420

theorem branch_shell_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w g : ℝ → E} {lam d G M : ℝ}
    (hlam : 1 / 2 ≤ lam ∨ lam = -(1 / 2)) (hd : 0 < d) (hG : 0 ≤ G)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w ((lam / s) • w s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2)
    (hM : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖w s‖ ^ 2) ≤ M) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε/2)..ε, ‖w s‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hwc : ContinuousOn w (Ioc 0 d) :=
    fun s hs => (hw s hs).continuousAt.continuousWithinAt
  rcases hlam with hl | hl
  · rcases lt_or_eq_of_le hl with hl | hl
    · let K := d ^ (-lam) * ‖w d‖
      let C := d ^ (lam - 1/2) * K + G / Real.sqrt (2*lam-1)
      apply CollarGlue1417.shell_average_tendsto_zero hd hwc (C := C)
      intro b hb
      have hp : b ^ lam ≤ d ^ (lam - 1/2) * Real.sqrt b := by
        have heq : lam = (lam - 1/2) + (1/2 : ℝ) := by ring
        calc
          b ^ lam = b ^ (lam - 1/2) * b ^ (1/2 : ℝ) := by
            conv_lhs => rw [heq]
            exact Real.rpow_add hb.1 _ _
          _ ≤ d ^ (lam - 1/2) * b ^ (1/2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hb.1.le hb.2 (by linarith)) (Real.rpow_nonneg hb.1.le _)
          _ = d ^ (lam - 1/2) * Real.sqrt b := by rw [Real.sqrt_eq_rpow]
      have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hd.le _) (norm_nonneg _)
      have h := DecayPos.decay hl hd hG hg hw he hb
      calc
        ‖w b‖ ≤ b ^ lam * K + G / Real.sqrt (2*lam-1) * Real.sqrt b := h
        _ ≤ (d ^ (lam - 1/2) * Real.sqrt b) * K +
            G / Real.sqrt (2*lam-1) * Real.sqrt b :=
          add_le_add_right (mul_le_mul_of_nonneg_right hp hK) _
        _ = C * Real.sqrt b := by dsimp [C]; ring
    · subst lam
      obtain ⟨hA, hb⟩ := Input2PoleCritical414.Consumer1436.shell_input hd hG hg hw he
      exact Input2PoleCritical414.log_shell_average_tendsto_zero hd hA hG hwc hb
  · subst lam
    have hsmall := Input2PoleCritical414.small_endpoint_of_sq_integral hd hwc hM
    have hw' : ∀ s ∈ Ioc 0 d,
        HasDerivAt w (((-1 / 2 : ℝ) / s) • w s + g s) s := by
      simpa only [neg_div] using hw
    exact CollarGlue1417.shell_average_tendsto_zero hd hwc
      (Input2PoleCritical414.critical_neg_bound hd hG hg hw' he hsmall)


end Input2BranchShell420
