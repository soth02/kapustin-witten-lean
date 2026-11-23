import CollarGlue1417
import CollarInterface1417
import Estimate
import DecayNegMain

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace Input2CollarShell400

theorem collar_shell_of_branches
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι]
    (α : E →L[ℝ] E) (P : ι → E →L[ℝ] E) (lam : ι → ℝ)
    (hP : ∀ (i : ι) (x : E), P i (α x) = lam i • P i x)
    (hsum : ∀ x : E, ∑ i, P i x = x)
    (hlam : ∀ i : ι, 1 / 2 < lam i ∨ lam i < -(1 / 2 : ℝ))
    {δ G M : ℝ} {v g : ℝ → E} (hδ : 0 < δ) (hG0 : 0 ≤ G)
    (hv : ∀ b ∈ Ioc 0 δ, HasDerivAt v ((1 / b) • α (v b) + g b) b)
    (hg : ContinuousOn g (Ioc 0 δ))
    (hGb : ∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖g s‖ ^ 2) ≤ G ^ 2)
    (hM : ∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖v s‖ ^ 2) ≤ M) :
    (∃ C : ℝ, ∀ b ∈ Ioc 0 δ, ‖v b‖ ≤ C * Real.sqrt b) ∧
      Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε / 2)..ε, ‖v s‖ ^ 2)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in ε..(2 * ε), ‖v s‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hc : ContinuousOn v (Ioc 0 δ) :=
    fun b hb => (hv b hb).continuousAt.continuousWithinAt
  have branches : ∀ i, ∃ C : ℝ, ∀ b ∈ Ioc 0 δ, ‖P i (v b)‖ ≤ C * Real.sqrt b := by
    intro i
    obtain ⟨hd, hg', he, hm, hn⟩ :=
      CollarInterface1417.branch_data (P i) α (hP i) hv hg hG0 hGb hM
    rcases hlam i with hp | hn'
    · refine ⟨δ ^ (lam i - 1/2) * (δ ^ (-lam i) * ‖P i (v δ)‖) +
        (‖P i‖ * G) / Real.sqrt (2 * lam i - 1), ?_⟩
      intro b hb
      have h1 := DecayPos.decay hp hδ hn hg' hd he hb
      have h2 := CollarGlue1417.pos_power_le_sqrt (A := δ ^ (-lam i) * ‖P i (v δ)‖) hp hb.1 hb.2
        (mul_nonneg (Real.rpow_nonneg hδ.le _) (norm_nonneg (P i (v δ))))
      exact h1.trans (by nlinarith [h2])
    · exact ⟨(‖P i‖ * G) / Real.sqrt (1 - 2 * lam i),
        KWDecayNeg.square_root_decay (lam i) δ (‖P i‖ * G) (‖P i‖ ^ 2 * M)
          (fun b => P i (v b)) (fun b => P i (g b)) hn' hδ hn hd hg' he hm⟩
  choose C hC using branches
  have hb : ∀ b ∈ Ioc 0 δ, ‖v b‖ ≤ (∑ i, C i) * Real.sqrt b := by
    intro b hb
    exact CollarGlue1417.sum_sqrt_bound P v C (hsum (v b)) (fun i => hC i b hb)
  have half := CollarGlue1417.shell_average_tendsto_zero hδ hc hb
  refine ⟨⟨∑ i, C i, hb⟩, half, ?_⟩
  have dilation : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun ε : ℝ => 2 * ε)
    · simpa using (tendsto_const_nhds.mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos (by norm_num : (0 : ℝ) < 2) hε
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 2)).mul (half.comp dilation)
  have eqn : (fun ε : ℝ => ε⁻¹ * (∫ s in ε..(2 * ε), ‖v s‖ ^ 2)) =
      (fun ε : ℝ => 2 * ((2 * ε)⁻¹ * (∫ s in ((2 * ε) / 2)..(2 * ε), ‖v s‖ ^ 2))) := by
    funext ε
    simp only [mul_div_cancel_left₀ ε (show (2 : ℝ) ≠ 0 by norm_num)]
    by_cases hε : ε = 0
    · simp [hε]
    · field_simp
      <;> ring
  rw [eqn]
  simpa using hlim


end Input2CollarShell400
