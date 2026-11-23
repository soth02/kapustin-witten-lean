import PoleSqueeze1443
import PoleChangeVariables1441
import PoleBranchSum1441
import ProductCutoffDerivSplit1442

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Input2PoleLimit434

theorem pole_limit_assembly {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    (hψnn : ∀ x, 0 ≤ ψ x) (hψle : ∀ x, ψ x ≤ 1)
    {L K : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L) (hK : 0 ≤ K)
    (ε R : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hR0 : ∀ n, 0 < R n) (hRlim : Tendsto R atTop (𝓝 0))
    (A : ℝ → F →L[ℝ] F) (v : ℝ → F) (hv : ContinuousOn v (Set.Ioo 0 1))
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ‖A b‖ ≤ K * Real.sqrt (1 - b ^ 2))
    (P : ℝ → Bool → (F →L[ℝ] F)) (W : Finset ℝ)
    (hsum : ∀ x : F, ∑ w ∈ W, (P w true x + P w false x) = x)
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hbr : ∀ w ∈ W, ∀ s : Bool, Tendsto (fun η : ℝ =>
      η⁻¹ * (∫ r in (η / 2)..η, ‖Real.sqrt r • P w s (v (Real.sqrt (1 - r ^ 2)))‖ ^ 2))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n => ∫ b, ((ψ (b / ε n) * (deriv ψ ((1 - b ^ 2) / R n ^ 2) *
        (-2 * b / R n ^ 2)) : ℝ) : ℂ) * ⟪v b, A b (v b)⟫_ℂ) atTop (𝓝 0) := by
  have hL' : 0 ≤ 2 * L := mul_nonneg (by norm_num) (le_trans (abs_nonneg _) (hL 0))
  have hroot : Tendsto (fun n => Real.sqrt (1 - R n ^ 2)) atTop (𝓝 1) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp ((hRlim.pow 2).const_sub 1)
  have hevent : ∀ᶠ n in atTop, R n < 1 ∧ ε n < Real.sqrt (1 - R n ^ 2) := by
    filter_upwards [hRlim.eventually (gt_mem_nhds zero_lt_one),
      hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)),
      hroot.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))] with n hn he hr
    exact ⟨hn, lt_trans he hr⟩
  have hsplit := hevent.mono (fun n hn =>
    Input2ProductCutoff428.product_cutoff_deriv_split ψ hψ hψ0 hψ1 hψnn hψle hL
      (hε0 n) (hR0 n) hn.1 hn.2)
  have hvt : ContinuousOn (fun r => v (Real.sqrt (1 - r ^ 2))) (Set.Ioc 0 d) := by
    apply hv.comp (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
    intro r hr
    have hr1 : r < 1 := lt_of_le_of_lt hr.2 hd1
    have hp : 0 < 1 - r ^ 2 := by nlinarith [hr.1]
    refine ⟨Real.sqrt_pos.mpr hp, ?_⟩
    calc Real.sqrt (1 - r ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt hp.le (by nlinarith [hr.1])
      _ = 1 := Real.sqrt_one
  exact Input2PoleSqueeze430.pole_part_tendsto_zero A v
    (fun n b => ψ (b / ε n) * (deriv ψ ((1 - b ^ 2) / R n ^ 2) * (-2 * b / R n ^ 2)))
    R hL' hK hv hA hR0 hRlim (hsplit.mono fun _ h => h.2.1)
    (hsplit.mono fun _ h => h.2.2.1)
    (fun ρ h0 h1 => Input2PoleShell427.pole_shell_change_of_variables v h0 h1 hv)
    (Input2PoleShell427.pole_shell_branch_sum P W hsum _ hd hvt hbr)

end Input2PoleLimit434
