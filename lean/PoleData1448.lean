import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false

open Set MeasureTheory

namespace Input2PoleBranchData434

theorem pole_branch_data {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M0 P : F →L[ℝ] F) (G : ℝ → F →L[ℝ] F) (μ : ℝ)
    (hP : ∀ x : F, P (M0 x) = μ • P x)
    {d K M : ℝ} (hd : 0 < d)
    (hGc : ContinuousOn G (Ioc 0 d)) (hGK : ∀ r ∈ Ioc 0 d, ‖G r‖ ≤ K)
    {v : ℝ → F}
    (hv : ∀ r ∈ Ioc 0 d, HasDerivAt v ((1 / r) • M0 (v r) + G r (v r)) r)
    (hM : ∀ a ∈ Ioc 0 d, (∫ r in a..d, r * ‖v r‖ ^ 2) ≤ M) :
    (∀ s ∈ Ioc 0 d, HasDerivAt (fun r : ℝ => Real.sqrt r • P (v r))
      (((μ + 1 / 2) / s) • (Real.sqrt s • P (v s)) + Real.sqrt s • P (G s (v s))) s) ∧
    ContinuousOn (fun r : ℝ => Real.sqrt r • P (G r (v r))) (Ioc 0 d) ∧
    (∃ Gc : ℝ, 0 ≤ Gc ∧ ∀ a ∈ Ioc 0 d,
      (∫ s in a..d, ‖Real.sqrt s • P (G s (v s))‖ ^ 2) ≤ Gc ^ 2) ∧
    (∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖Real.sqrt s • P (v s)‖ ^ 2) ≤ ‖P‖ ^ 2 * M) := by
  have vc : ContinuousOn v (Ioc 0 d) :=
    fun s hs => (hv s hs).continuousAt.continuousWithinAt
  have pc := P.continuous.comp_continuousOn vc
  have gc := P.continuous.comp_continuousOn (hGc.clm_apply vc)
  have wc := Real.continuous_sqrt.continuousOn.smul pc
  have fc := Real.continuous_sqrt.continuousOn.smul gc
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (hGK d ⟨hd, le_rfl⟩)
  have hM0 : 0 ≤ M := by simpa using hM d ⟨hd, le_rfl⟩
  have sn (s : ℝ) (hs : 0 ≤ s) (y : F) :
      ‖Real.sqrt s • y‖ ^ 2 = s * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs]
  have bound (Q : ℝ → F) (hc : ContinuousOn Q (Ioc 0 d)) (C : ℝ)
      (hb : ∀ s ∈ Ioc 0 d, ‖Q s‖ ^ 2 ≤ C * (s * ‖v s‖ ^ 2))
      (hC : 0 ≤ C) : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖Q s‖ ^ 2) ≤ C * M := by
    intro a ha
    have sub : Icc a d ⊆ Ioc 0 d := fun s hs => ⟨lt_of_lt_of_le ha.1 hs.1, hs.2⟩
    have vi := ((continuousOn_id.mul (vc.norm.pow 2)).mono sub).intervalIntegrable_of_Icc ha.2 (μ := volume)
    have qi := ((hc.norm.pow 2).mono sub).intervalIntegrable_of_Icc ha.2 (μ := volume)
    calc
      (∫ s in a..d, ‖Q s‖ ^ 2) ≤ ∫ s in a..d, C * (s * ‖v s‖ ^ 2) :=
        intervalIntegral.integral_mono_on ha.2 qi (vi.const_mul C) (fun s hs => hb s (sub hs))
      _ = C * (∫ s in a..d, s * ‖v s‖ ^ 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ C * M := mul_le_mul_of_nonneg_left (hM a ha) hC
  have wb := bound _ wc (‖P‖ ^ 2) (fun s hs => by
    rw [sn s hs.1.le]
    have h := P.le_opNorm (v s)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [Function.comp_apply, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left h2 hs.1.le) (sq_nonneg _)
  have fb := bound _ fc ((‖P‖ * K) ^ 2) (fun s hs => by
    rw [sn s hs.1.le]
    have h : ‖P (G s (v s))‖ ≤ (‖P‖ * K) * ‖v s‖ := calc
      _ ≤ ‖P‖ * ‖G s (v s)‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (‖G s‖ * ‖v s‖) := mul_le_mul_of_nonneg_left ((G s).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖P‖ * (K * ‖v s‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hGK s hs) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [Function.comp_apply, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left h2 hs.1.le) (sq_nonneg _)
  refine ⟨?_, fc, ⟨‖P‖ * K * Real.sqrt M, ?_, ?_⟩, wb⟩
  · intro s hs
    have hp := P.hasFDerivAt.comp_hasDerivAt s (hv s hs)
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hs.1)).smul hp
    apply h.congr_deriv
    simp only [map_add, map_smul, hP, smul_add, smul_smul, Function.comp_apply]
    rw [add_right_comm, ← add_smul]
    have coeff : Real.sqrt s * (1 / s * μ) + 1 / (2 * Real.sqrt s) =
        ((μ + 1 / 2) / s) * Real.sqrt s := by
      have hsq := Real.sq_sqrt hs.1.le
      have hn := ne_of_gt (Real.sqrt_pos.2 hs.1)
      field_simp [ne_of_gt hs.1, hn]
      nlinarith [hsq]
    rw [coeff]
  · exact mul_nonneg (mul_nonneg (norm_nonneg _) hK) (Real.sqrt_nonneg _)
  · intro a ha
    calc
      _ ≤ (‖P‖ * K) ^ 2 * M := fb a ha
      _ = _ := by rw [mul_pow (‖P‖ * K), Real.sq_sqrt hM0]

end Input2PoleBranchData434
