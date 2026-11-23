import PoleCutoffBound1441
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.ContinuousOn

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Input2PoleSqueeze430

theorem pole_part_tendsto_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : ℝ → F →L[ℝ] F) (v : ℝ → F) (q : ℕ → ℝ → ℝ) (R : ℕ → ℝ) {L K : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hv : ContinuousOn v (Set.Ioo 0 1))
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ‖A b‖ ≤ K * Real.sqrt (1 - b ^ 2))
    (hR0 : ∀ n, 0 < R n) (hRlim : Tendsto R atTop (𝓝 0))
    (hq0 : ∀ᶠ n in atTop, ∀ b,
      b ∉ Set.Ioo (Real.sqrt (1 - R n ^ 2)) (Real.sqrt (1 - R n ^ 2 / 4)) → q n b = 0)
    (hqb : ∀ᶠ n in atTop,
      ∀ b ∈ Set.Ioo (Real.sqrt (1 - R n ^ 2)) (Real.sqrt (1 - R n ^ 2 / 4)),
        |q n b| ≤ L * b / (R n * Real.sqrt (1 - b ^ 2)))
    (hcov : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∫ b in (Real.sqrt (1 - ρ ^ 2))..(Real.sqrt (1 - ρ ^ 2 / 4)), b * ‖v b‖ ^ 2 =
        ∫ r in (ρ / 2)..ρ, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2)
    (hbsum : Tendsto (fun ε : ℝ =>
      ε⁻¹ * (∫ r in (ε/2)..ε, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n => ∫ b, ((q n b : ℝ) : ℂ) * ⟪v b, A b (v b)⟫_ℂ) atTop (𝓝 0) := by
  have hRw : Tendsto R atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within R hRlim
      (Eventually.of_forall hR0)
  have hR1 : ∀ᶠ n in atTop, R n < 1 := hRlim.eventually (gt_mem_nhds zero_lt_one)
  have hbound : ∀ᶠ n in atTop,
      ‖∫ b, ((q n b : ℝ) : ℂ) * ⟪v b, A b (v b)⟫_ℂ‖ ≤
        (L * K) * ((R n)⁻¹ *
          (∫ r in (R n / 2)..R n, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2)) := by
    filter_upwards [hR1, hq0, hqb] with n hn hzero hsize
    have h := Input2PoleShell427.pole_shell_cutoff_bound A v (q n)
      (hR0 n) hn hL hK hv hA hzero hsize
    rw [hcov (R n) (hR0 n) hn] at h
    simpa only [div_eq_mul_inv, mul_assoc] using h
  have hlim := (hbsum.comp hRw).const_mul (L * K)
  exact squeeze_zero_norm' hbound (by simpa only [mul_zero] using hlim)

end Input2PoleSqueeze430
