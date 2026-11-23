import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KerRealDyadicTrace776

/-- The energy of a positive subinterval is bounded by the energy of the ray. -/
theorem interval_energy_le {e : ℝ → ℝ} (he : IntegrableOn e (Ioi 0))
    (hn : ∀ t, 0 < t → 0 ≤ e t) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, e t) ≤ ∫ t in Ioi 0, e t := by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_set he
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hn t ht
  · exact Eventually.of_forall (fun t ht => lt_trans ha ht.1)

/-- A dyadic-slab estimate.  No boundary value or boundary limit is assumed.
The hypotheses are local scalar inequalities, not the compact horizontal trace. -/
theorem dyadic_trace_bound {f g e : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (he : IntegrableOn e (Ioi 0)) (hn : ∀ t, 0 < t → 0 ≤ e t)
    (hval : ∀ t, 0 < t → f t ≤ t ^ 2 * e t)
    (hgrad : ∀ t, 0 < t → |g t| ≤ t * e t)
    {y : ℝ} (hy : 0 < y) :
    f y ≤ 6 * y * ∫ t in Ioi 0, e t := by
  have hyy : y ≤ 2*y := by linarith
  have hsub : Icc y (2*y) ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hy ht.1
  have hfi : IntervalIntegrable f volume y (2*y) :=
    (hf.mono hsub).intervalIntegrable_of_Icc hyy
  have hei : IntervalIntegrable e volume y (2*y) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hyy]
    exact he.mono_set (fun t ht => lt_trans hy ht.1)
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hyy) (hf.mono hsub)
  have hlow : y * f s ≤ ∫ t in y..2*y, f t := by
    have hh := intervalIntegral.integral_mono_on hyy
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => f s) volume y (2*y))
      hfi (fun t ht => hmin ht)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, show 2*y-y=y by ring] using hh
  have hhigh : (∫ t in y..2*y, f t) ≤ (4*y^2) * ∫ t in Ioi 0, e t := by
    calc
      _ ≤ ∫ t in y..2*y, (4*y^2) * e t := by
        apply intervalIntegral.integral_mono_on hyy hfi (hei.const_mul _)
        intro t ht
        have hp := hn t (hsub ht)
        have ht2 : t^2 ≤ 4*y^2 := by
          have hplus : 0 ≤ 2*y+t := by linarith [ht.1]
          nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hplus]
        exact (hval t (hsub ht)).trans (mul_le_mul_of_nonneg_right ht2 hp)
      _ = (4*y^2) * ∫ t in y..2*y, e t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (interval_energy_le he hn hy hyy) (by positivity)
  have hsmall : f s ≤ 4*y * ∫ t in Ioi 0, e t := by
    nlinarith [hlow.trans hhigh]
  have hgs : IntervalIntegrable g volume y s :=
    (hg.mono (show Icc y s ⊆ Ioi (0 : ℝ) from
    fun t ht => lt_of_lt_of_le hy ht.1)).intervalIntegrable_of_Icc hs.1
  have hes : IntervalIntegrable e volume y s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
    exact he.mono_set (fun t ht => lt_trans hy ht.1)
  have hftc : (∫ t in y..s, g t) = f s - f y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hs.1] at ht
      exact hd t (lt_of_lt_of_le hy ht.1)
    · exact hgs
  have hdiff : f y - f s ≤ 2*y * ∫ t in Ioi 0, e t := by
    calc
      _ ≤ |f s - f y| := by rw [abs_sub_comm]; exact le_abs_self _
      _ = ‖∫ t in y..s, g t‖ := by rw [hftc, Real.norm_eq_abs]
      _ ≤ ∫ t in y..s, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ t in y..s, (2*y) * e t := by
        apply intervalIntegral.integral_mono_on hs.1 hgs.norm (hes.const_mul _)
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le hy ht.1
        rw [Real.norm_eq_abs]
        exact (hgrad t htpos).trans
          (mul_le_mul_of_nonneg_right (ht.2.trans hs.2) (hn t htpos))
      _ = (2*y) * ∫ t in y..s, e t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (interval_energy_le he hn hy hs.1) (by positivity)
  linarith

/-- Scalar finite-energy trace estimate with a freely chosen dominating density. -/
theorem scalar_trace_bound {u e : ℝ → ℝ}
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) u (Ioi 0))
    (he : IntegrableOn e (Ioi 0))
    (hdom : ∀ t, 0 < t → (u t / t)^2 + (deriv u t)^2 ≤ e t)
    {y : ℝ} (hy : 0 < y) :
    (u y)^2 ≤ 6*y * ∫ t in Ioi 0, e t := by
  have hc := hu.continuousOn
  have hdc := hu.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  apply dyadic_trace_bound (hc.pow 2) ((continuousOn_const.mul hc).mul hdc)
    (g := fun t => 2*u t*deriv u t)
  · intro t ht
    have hd := ((hu.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt.pow 2
    simpa using hd
  · exact he
  · intro t ht
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hdom t ht)
  · intro t ht
    have hrec : t * (u t / t) = u t := by field_simp [ne_of_gt ht]
    have hsq := congrArg (fun a : ℝ => a^2) hrec
    have h := mul_le_mul_of_nonneg_left (hdom t ht) (sq_nonneg t)
    nlinarith [sq_nonneg (deriv u t)]
  · intro t ht
    have hrec : t * (u t / t) = u t := by field_simp [ne_of_gt ht]
    have hmul := congrArg (fun a : ℝ => a * deriv u t) hrec
    have h := mul_le_mul_of_nonneg_left (hdom t ht) ht.le
    have hp := mul_nonneg ht.le (sq_nonneg (u t/t + deriv u t))
    have hm := mul_nonneg ht.le (sq_nonneg (u t/t - deriv u t))
    rw [abs_le]
    constructor <;> nlinarith
  · exact hy

end KerRealDyadicTrace776
