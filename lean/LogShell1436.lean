import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace Input2PoleCritical414

/-- Step (1), the logarithm window: for `0 < ε ≤ d` and `s ∈ [ε/2, ε]`,
`0 ≤ log (d / s) ≤ log (2 d / ε)`. -/
theorem log_shell_log_window {d ε s : ℝ} (hd : 0 < d) (hε : 0 < ε) (hεd : ε ≤ d)
    (hs : s ∈ Icc (ε/2) ε) :
    0 ≤ Real.log (d / s) ∧ Real.log (d / s) ≤ Real.log (2 * d / ε) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hsd : s ≤ d := hs.2.trans hεd
  refine ⟨Real.log_nonneg ((one_le_div hs0).mpr hsd), ?_⟩
  apply Real.log_le_log (div_pos hd hs0)
  rw [div_le_div_iff₀ hs0 hε]
  nlinarith [hs.1]

/-- Step (1), the pointwise square bound on the half shell:
`‖w s‖ ^ 2 ≤ 2 ε (A ^ 2 + G ^ 2 log (2 d / ε))` for `s ∈ [ε/2, ε]`, `0 < ε ≤ d`. -/
theorem log_shell_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} {d A G ε s : ℝ} (hd : 0 < d) (hG : 0 ≤ G)
    (hb : ∀ b ∈ Ioc 0 d, ‖w b‖ ≤ Real.sqrt b * (A + G * Real.sqrt (Real.log (d / b))))
    (hε : 0 < ε) (hεd : ε ≤ d) (hs : s ∈ Icc (ε/2) ε) :
    ‖w s‖ ^ 2 ≤ 2 * ε * (A ^ 2 + G ^ 2 * Real.log (2 * d / ε)) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hsd : s ≤ d := hs.2.trans hεd
  obtain ⟨hL0, hLK⟩ := log_shell_log_window hd hε hεd hs
  have h := hb s ⟨hs0, hsd⟩
  have hsqL : Real.sqrt (Real.log (d / s)) ^ 2 = Real.log (d / s) := Real.sq_sqrt hL0
  have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have h2 : ‖w s‖ ^ 2 ≤ (Real.sqrt s * (A + G * Real.sqrt (Real.log (d / s)))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : (Real.sqrt s * (A + G * Real.sqrt (Real.log (d / s)))) ^ 2
      = s * (A + G * Real.sqrt (Real.log (d / s))) ^ 2 := by
    rw [mul_pow, hsqs]
  have h4 : (A + G * Real.sqrt (Real.log (d / s))) ^ 2
      ≤ 2 * (A ^ 2 + G ^ 2 * Real.log (d / s)) := by
    have hB : (G * Real.sqrt (Real.log (d / s))) ^ 2 = G ^ 2 * Real.log (d / s) := by
      rw [mul_pow, hsqL]
    nlinarith [sq_nonneg (A - G * Real.sqrt (Real.log (d / s)))]
  have h5 : A ^ 2 + G ^ 2 * Real.log (d / s) ≤ A ^ 2 + G ^ 2 * Real.log (2 * d / ε) := by
    have := mul_le_mul_of_nonneg_left hLK (sq_nonneg G)
    linarith
  have h6 : 0 ≤ A ^ 2 + G ^ 2 * Real.log (d / s) :=
    add_nonneg (sq_nonneg A) (mul_nonneg (sq_nonneg G) hL0)
  have hG' : 0 ≤ G := hG
  calc ‖w s‖ ^ 2 ≤ s * (A + G * Real.sqrt (Real.log (d / s))) ^ 2 := h2.trans_eq h3
    _ ≤ s * (2 * (A ^ 2 + G ^ 2 * Real.log (d / s))) :=
        mul_le_mul_of_nonneg_left h4 hs0.le
    _ ≤ ε * (2 * (A ^ 2 + G ^ 2 * Real.log (2 * d / ε))) := by
        apply mul_le_mul hs.2 (by linarith) (by linarith) hε.le
    _ = 2 * ε * (A ^ 2 + G ^ 2 * Real.log (2 * d / ε)) := by ring

/-- Step (2), the integrated half-shell bound:
`0 ≤ ∫_{ε/2}^{ε} ‖w‖² ≤ ε² (A² + G² log (2 d / ε))` for `0 < ε ≤ d`. -/
theorem log_shell_integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} {d A G ε : ℝ} (hd : 0 < d) (hG : 0 ≤ G)
    (hw : ContinuousOn w (Ioc 0 d))
    (hb : ∀ b ∈ Ioc 0 d, ‖w b‖ ≤ Real.sqrt b * (A + G * Real.sqrt (Real.log (d / b))))
    (hε : 0 < ε) (hεd : ε ≤ d) :
    0 ≤ (∫ s in (ε/2)..ε, ‖w s‖ ^ 2) ∧
    (∫ s in (ε/2)..ε, ‖w s‖ ^ 2) ≤ ε ^ 2 * (A ^ 2 + G ^ 2 * Real.log (2 * d / ε)) := by
  have hab : ε/2 ≤ ε := by linarith
  have hsub : Icc (ε/2) ε ⊆ Ioc 0 d := by
    intro s hs; exact ⟨by linarith [hs.1], hs.2.trans hεd⟩
  have hi : IntervalIntegrable (fun s => ‖w s‖ ^ 2) volume (ε/2) ε :=
    ContinuousOn.intervalIntegrable_of_Icc hab ((hw.mono hsub).norm.pow 2)
  refine ⟨intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg _), ?_⟩
  calc (∫ s in (ε/2)..ε, ‖w s‖ ^ 2)
      ≤ ∫ _ in (ε/2)..ε, 2 * ε * (A ^ 2 + G ^ 2 * Real.log (2 * d / ε)) := by
        apply intervalIntegral.integral_mono_on hab hi (continuous_const.intervalIntegrable _ _)
        intro s hs
        exact log_shell_pointwise hd hG hb hε hεd hs
    _ = ε ^ 2 * (A ^ 2 + G ^ 2 * Real.log (2 * d / ε)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Step (4), the majorant tends to zero:
`ε A² + G² (ε log (2 d) - log ε · ε) → 0` as `ε → 0⁺`. -/
theorem log_shell_majorant_tendsto {d A G : ℝ} :
    Tendsto (fun ε : ℝ => ε * A ^ 2 + G ^ 2 * (ε * Real.log (2 * d) - Real.log ε * ε))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => Real.log ε * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := (h1.mul_const (A ^ 2)).add (((h1.mul_const (Real.log (2 * d))).sub h2).const_mul (G ^ 2))
  simpa using h

theorem log_shell_average_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} {d A G : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hw : ContinuousOn w (Ioc 0 d))
    (hb : ∀ b ∈ Ioc 0 d, ‖w b‖ ≤ Real.sqrt b * (A + G * Real.sqrt (Real.log (d / b)))) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε/2)..ε, ‖w s‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ d := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with ε hε hεd
    exact ⟨hε, hεd.le⟩
  apply squeeze_zero' ?_ ?_ (log_shell_majorant_tendsto (d := d) (A := A) (G := G))
  · filter_upwards [he] with ε hε
    exact mul_nonneg (inv_nonneg.mpr hε.1.le) (log_shell_integral_bound hd hG hw hb hε.1 hε.2).1
  · filter_upwards [he] with ε hε
    have h := mul_le_mul_of_nonneg_left (log_shell_integral_bound hd hG hw hb hε.1 hε.2).2
      (inv_nonneg.mpr hε.1.le)
    have hlog : Real.log (2 * d / ε) = Real.log (2 * d) - Real.log ε :=
      Real.log_div (mul_pos two_pos hd).ne' hε.1.ne'
    have heq : ε⁻¹ * (ε ^ 2 * (A ^ 2 + G ^ 2 * Real.log (2 * d / ε)))
        = ε * A ^ 2 + G ^ 2 * (ε * Real.log (2 * d) - Real.log ε * ε) := by
      have hinv : ε⁻¹ * ε ^ 2 = ε := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hε.1.ne', one_mul]
      rw [hlog, ← mul_assoc, hinv]; ring
    exact h.trans_eq heq

end Input2PoleCritical414
