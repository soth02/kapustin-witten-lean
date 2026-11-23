import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace CollarGlue1417
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem norm_sq_project (P : E →L[ℝ] E) (z : E) :
    ‖P z‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖z‖ ^ 2 := by
  have h := P.le_opNorm z
  nlinarith [norm_nonneg (P z), norm_nonneg P, norm_nonneg z]

theorem projected_energy (P : E →L[ℝ] E) {f : ℝ → E} {a δ K : ℝ}
    (ha : 0 < a) (haδ : a ≤ δ) (hf : ContinuousOn f (Ioc 0 δ))
    (hK : (∫ s in a..δ, ‖f s‖ ^ 2) ≤ K) :
    (∫ s in a..δ, ‖P (f s)‖ ^ 2) ≤ ‖P‖ ^ 2 * K := by
  have hsub : Icc a δ ⊆ Ioc 0 δ := fun s hs => ⟨ha.trans_le hs.1, hs.2⟩
  have hi : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume a δ :=
    ContinuousOn.intervalIntegrable_of_Icc haδ ((hf.mono hsub).norm.pow 2)
  have hj : IntervalIntegrable (fun s => ‖P (f s)‖ ^ 2) volume a δ :=
    ContinuousOn.intervalIntegrable_of_Icc haδ ((P.continuous.comp_continuousOn (hf.mono hsub)).norm.pow 2)
  calc
    _ ≤ ∫ s in a..δ, ‖P‖ ^ 2 * ‖f s‖ ^ 2 :=
      intervalIntegral.integral_mono_on haδ hj (hi.const_mul _) (fun s _ => norm_sq_project P (f s))
    _ = ‖P‖ ^ 2 * (∫ s in a..δ, ‖f s‖ ^ 2) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (sq_nonneg _)

theorem branch_equation (P α : E →L[ℝ] E) {lam δ G M : ℝ} {v g : ℝ → E}
    (hP : ∀ x, P (α x) = lam • P x)
    (hv : ∀ b ∈ Ioc 0 δ, HasDerivAt v ((1 / b) • α (v b) + g b) b)
    (hg : ContinuousOn g (Ioc 0 δ))
    (hG : ∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖g s‖ ^ 2) ≤ G ^ 2)
    (hM : ∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖v s‖ ^ 2) ≤ M) :
    (∀ b ∈ Ioc 0 δ, HasDerivAt (fun s => P (v s))
      ((lam / b) • P (v b) + P (g b)) b) ∧
    ContinuousOn (fun s => P (g s)) (Ioc 0 δ) ∧
    (∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖P (g s)‖ ^ 2) ≤ (‖P‖ * G) ^ 2) ∧
    (∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖P (v s)‖ ^ 2) ≤ ‖P‖ ^ 2 * M) := by
  refine ⟨?_, P.continuous.comp_continuousOn hg, ?_, ?_⟩
  · intro b hb
    have h := P.hasFDerivAt.comp_hasDerivAt b (hv b hb)
    simpa only [Function.comp_def, map_add, map_smul, hP, smul_smul, one_div_mul_eq_div] using h
  · intro a ha
    simpa only [mul_pow] using projected_energy P ha.1 ha.2 hg (hG a ha)
  · intro a ha
    exact projected_energy P ha.1 ha.2
      (fun b hb => (hv b hb).continuousAt.continuousWithinAt) (hM a ha)

theorem pos_power_le_sqrt {lam b δ A : ℝ} (hlam : 1/2 < lam)
    (hb : 0 < b) (hbδ : b ≤ δ) (hA : 0 ≤ A) :
    b ^ lam * A ≤ (δ ^ (lam - 1/2) * A) * Real.sqrt b := by
  have hpow := Real.rpow_le_rpow hb.le hbδ (show 0 ≤ lam - 1/2 by linarith)
  have heq : b ^ lam = b ^ (lam - 1/2) * Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]; congr 1 <;> ring
  rw [heq]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hpow (mul_nonneg hA (Real.sqrt_nonneg b))

theorem sum_sqrt_bound {ι : Type*} [Fintype ι] (P : ι → E →L[ℝ] E)
    (v : ℝ → E) (C : ι → ℝ) {b : ℝ}
    (hsum : ∑ i, P i (v b) = v b)
    (hbound : ∀ i, ‖P i (v b)‖ ≤ C i * Real.sqrt b) :
    ‖v b‖ ≤ (∑ i, C i) * Real.sqrt b := by
  calc
    ‖v b‖ = ‖∑ i, P i (v b)‖ := congrArg norm hsum.symm
    _ ≤ ∑ i, ‖P i (v b)‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * Real.sqrt b := Finset.sum_le_sum (fun i _ => hbound i)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem shell_bound {v : ℝ → E} {δ C ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    (hv : ContinuousOn v (Ioc 0 δ))
    (hb : ∀ b ∈ Ioc 0 δ, ‖v b‖ ≤ C * Real.sqrt b) :
    0 ≤ (∫ s in (ε/2)..ε, ‖v s‖ ^ 2) ∧
    (∫ s in (ε/2)..ε, ‖v s‖ ^ 2) ≤ (3/8 : ℝ) * C^2 * ε^2 := by
  have hab : ε/2 ≤ ε := by linarith
  have hsub : Icc (ε/2) ε ⊆ Ioc 0 δ := by
    intro s hs; exact ⟨by linarith [hs.1], hs.2.trans hεδ⟩
  have hi : IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume (ε/2) ε :=
    ContinuousOn.intervalIntegrable_of_Icc hab ((hv.mono hsub).norm.pow 2)
  refine ⟨intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg _), ?_⟩
  calc
    _ ≤ ∫ s in (ε/2)..ε, C^2 * s := by
      apply intervalIntegral.integral_mono_on hab hi
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      intro s hs
      have h := hb s (hsub hs)
      have hs0 : 0 ≤ s := (hsub hs).1.le
      have hsq := Real.sq_sqrt hs0
      have hh := mul_self_le_mul_self (norm_nonneg (v s)) h
      simpa only [id_eq, ← pow_two, mul_pow, hsq] using hh
    _ = (3/8 : ℝ) * C^2 * ε^2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem shell_average_tendsto_zero {v : ℝ → E} {δ C : ℝ} (hδ : 0 < δ)
    (hv : ContinuousOn v (Ioc 0 δ))
    (hb : ∀ b ∈ Ioc 0 δ, ‖v b‖ ≤ C * Real.sqrt b) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε/2)..ε, ‖v s‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε hε hεδ
    exact ⟨hε, hεδ.le⟩
  apply squeeze_zero' ?_ ?_ (show Tendsto (fun ε : ℝ => (3/8 : ℝ) * C^2 * ε) (𝓝[>] 0) (𝓝 0) by
    simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0))))
  · filter_upwards [he] with ε hε
    exact mul_nonneg (inv_nonneg.mpr hε.1.le) (shell_bound hε.1 hε.2 hv hb).1
  · filter_upwards [he] with ε hε
    have h := mul_le_mul_of_nonneg_left (shell_bound hε.1 hε.2 hv hb).2 (inv_nonneg.mpr hε.1.le)
    have heq : ε⁻¹ * ((3/8 : ℝ) * C^2 * ε^2) = (3/8 : ℝ) * C^2 * ε := by
      field_simp [hε.1.ne']; ring
    exact h.trans_eq heq
end CollarGlue1417
