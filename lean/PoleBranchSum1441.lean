import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology
namespace Input2PoleShell427
namespace PoleBranchSum1441

theorem finite_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → Bool → (F →L[ℝ] F)) (W : Finset ℝ)
    (hsum : ∀ x : F, ∑ w ∈ W, (P w true x + P w false x) = x) (x : F) :
    ‖x‖ ^ 2 ≤ 2 * (W.card : ℝ) *
      ∑ w ∈ W, (‖P w true x‖ ^ 2 + ‖P w false x‖ ^ 2) := by
  have hn : ‖x‖ ≤ ∑ w ∈ W, (‖P w true x‖ + ‖P w false x‖) := by
    calc
      ‖x‖ = ‖∑ w ∈ W, (P w true x + P w false x)‖ := congrArg norm (hsum x).symm
      _ ≤ ∑ w ∈ W, ‖P w true x + P w false x‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun w _ => norm_add_le _ _
  have hs := sq_sum_le_card_mul_sum_sq (s := W)
    (f := fun w => ‖P w true x‖ + ‖P w false x‖)
  have ht : (∑ w ∈ W, (‖P w true x‖ + ‖P w false x‖) ^ 2) ≤
      2 * ∑ w ∈ W, (‖P w true x‖ ^ 2 + ‖P w false x‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => by nlinarith [sq_nonneg (‖P w true x‖ - ‖P w false x‖)]
  have hsq : ‖x‖ ^ 2 ≤ (∑ w ∈ W, (‖P w true x‖ + ‖P w false x‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hc := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg W.card : (0 : ℝ) ≤ W.card)
  nlinarith

theorem sqrt_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 ≤ r) (y : F) : ‖Real.sqrt r • y‖ ^ 2 = r * ‖y‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr]

end PoleBranchSum1441

theorem pole_shell_branch_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → Bool → (F →L[ℝ] F)) (W : Finset ℝ)
    (hsum : ∀ x : F, ∑ w ∈ W, (P w true x + P w false x) = x)
    (v : ℝ → F) {d : ℝ} (hd : 0 < d) (hv : ContinuousOn v (Set.Ioc 0 d))
    (hbr : ∀ w ∈ W, ∀ s : Bool, Tendsto (fun ε : ℝ =>
      ε⁻¹ * (∫ r in (ε/2)..ε, ‖Real.sqrt r • P w s (v r)‖ ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (∫ r in (ε/2)..ε, r * ‖v r‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  let B := fun (w : ℝ) (s : Bool) (r : ℝ) => ‖Real.sqrt r • P w s (v r)‖ ^ 2
  have hlim : Tendsto (fun ε : ℝ => 2 * (W.card : ℝ) * ∑ w ∈ W,
      (ε⁻¹ * (∫ r in (ε/2)..ε, B w true r) +
       ε⁻¹ * (∫ r in (ε/2)..ε, B w false r))) (𝓝[>] 0) (𝓝 0) := by
    convert (tendsto_finset_sum W (fun w hw => (hbr w hw true).add (hbr w hw false))).const_mul
      (2 * (W.card : ℝ)) using 1 <;> simp [B]
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < d := Ioo_mem_nhdsGT hd
  have bounds : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ε⁻¹ * (∫ r in (ε/2)..ε, r * ‖v r‖ ^ 2) ∧
      ε⁻¹ * (∫ r in (ε/2)..ε, r * ‖v r‖ ^ 2) ≤
        2 * (W.card : ℝ) * ∑ w ∈ W,
        (ε⁻¹ * (∫ r in (ε/2)..ε, B w true r) +
         ε⁻¹ * (∫ r in (ε/2)..ε, B w false r)) := by
    filter_upwards [he] with ε hε
    have hab : ε/2 ≤ ε := by linarith [hε.1]
    have hsub : Set.Icc (ε/2) ε ⊆ Set.Ioc 0 d := by
      intro r hr; constructor <;> linarith [hr.1, hr.2, hε.1, hε.2]
    have hc := hv.mono hsub
    have hbc (w : ℝ) (s : Bool) : ContinuousOn (B w s) (Set.Icc (ε/2) ε) :=
      ((Real.continuous_sqrt.continuousOn.smul ((P w s).continuous.comp_continuousOn hc)).norm).pow 2
    have hbi (w : ℝ) (s : Bool) : IntervalIntegrable (B w s) volume (ε/2) ε :=
      (hbc w s).intervalIntegrable_of_Icc hab
    have hti : IntervalIntegrable (fun r => r * ‖v r‖ ^ 2) volume (ε/2) ε :=
      (continuousOn_id.mul (hc.norm.pow 2)).intervalIntegrable_of_Icc hab
    have hsc : ContinuousOn (fun r => ∑ w ∈ W, (B w true r + B w false r))
        (Set.Icc (ε/2) ε) := continuousOn_finset_sum W fun w _ => (hbc w true).add (hbc w false)
    have hsi := hsc.intervalIntegrable_of_Icc hab (μ := volume)
    have hi := intervalIntegral.integral_mono_on hab hti (hsi.const_mul (2 * (W.card : ℝ)))
      (fun r hr => by
        have hr0 : 0 ≤ r := (hsub hr).1.le
        have hh := mul_le_mul_of_nonneg_left (PoleBranchSum1441.finite_bound P W hsum (v r)) hr0
        simp only [B, PoleBranchSum1441.sqrt_norm hr0]
        simpa only [Finset.mul_sum, mul_add, mul_left_comm, mul_assoc] using hh)
    have heq : (∫ r in (ε/2)..ε, 2 * (W.card : ℝ) * ∑ w ∈ W, (B w true r + B w false r)) =
        2 * (W.card : ℝ) * ∑ w ∈ W, ((∫ r in (ε/2)..ε, B w true r) + (∫ r in (ε/2)..ε, B w false r)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
      · congr 1; apply Finset.sum_congr rfl; intro w hw
        exact intervalIntegral.integral_add (hbi w true) (hbi w false)
      · intro w hw; exact (hbi w true).add (hbi w false)
    constructor
    · apply mul_nonneg (inv_nonneg.mpr hε.1.le)
      apply intervalIntegral.integral_nonneg hab
      intro r hr
      exact mul_nonneg (by linarith [hr.1]) (sq_nonneg _)
    · have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hε.1.le)
      rw [heq] at hh
      convert hh using 1 <;> simp only [Finset.mul_sum, mul_add] <;> ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
end Input2PoleShell427
