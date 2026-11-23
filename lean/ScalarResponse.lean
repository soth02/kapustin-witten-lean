import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The actual exponential divided difference with its removable value at zero.
No scalar PDE, global coefficient gap or existence claim is included. -/
noncomputable section
open scoped Topology
namespace KWScalarResponse

def response (s : ℝ) : ℝ := if s = 0 then 2 else (1-Real.exp (-2*s))/s

theorem response_zero : response 0 = 2 := by simp [response]

theorem response_mul (s : ℝ) : response s * s = 1-Real.exp (-2*s) := by
  by_cases hs : s = 0
  · subst s
    simp [response]
  · simp [response,hs]

theorem lower_bound (s K : ℝ) (hK : 0 ≤ K) (hsK : |s| ≤ K) :
    2*Real.exp (-2*K) ≤ response s := by
  have heK : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have ht := Real.add_one_le_exp (-2*s)
    have htwo : 2 ≤ response s := by
      rw [response,if_neg (ne_of_lt hs)]
      apply (le_div_iff_of_neg hs).mpr
      linarith
    linarith
  · rw [response_zero]
    linarith
  · have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*s))
      (Real.exp_pos (-2*s)).le
    have hcancel : Real.exp (2*s)*Real.exp (-2*s) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [hcancel] at ht
    have hlocal : 2*Real.exp (-2*s) ≤ response s := by
      rw [response,if_neg (ne_of_gt hs)]
      apply (le_div_iff₀ hs).mpr
      nlinarith
    have hsk := le_trans (le_abs_self s) hsK
    have hexp : Real.exp (-2*K) ≤ Real.exp (-2*s) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

theorem positive (s : ℝ) : 0 < response s := by
  have hb := lower_bound s |s| (abs_nonneg s) le_rfl
  have he : 0 < 2*Real.exp (-2*|s|) := mul_pos (by norm_num) (Real.exp_pos _)
  exact lt_of_lt_of_le he hb

private theorem continuous_at_zero : ContinuousAt response 0 := by
  have hg : HasDerivAt (fun s : ℝ => 1-Real.exp (-2*s)) 2 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul (-2)).exp).const_sub 1 using 1
    norm_num
  have he : Function.update (fun s : ℝ =>
      ((1-Real.exp (-2*s))-(1-Real.exp (-2*0)))/(s-0)) 0 2 = response := by
    funext s
    simp only [Function.update_apply,response,mul_zero,Real.exp_zero,sub_self,sub_zero]
  rw [← he]
  exact hg.continuousAt_div

theorem continuous : Continuous response := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst s
    exact continuous_at_zero
  · have hl : ContinuousAt (fun t : ℝ => -2*t) s := continuousAt_const.mul continuousAt_id
    have he : ContinuousAt (fun t : ℝ => Real.exp (-2*t)) s :=
      Real.continuous_exp.continuousAt.comp hl
    have hn : ContinuousAt (fun t : ℝ => 1-Real.exp (-2*t)) s := continuousAt_const.sub he
    have hq : ContinuousAt (fun t : ℝ => (1-Real.exp (-2*t))/t) s := hn.div continuousAt_id hs
    apply hq.congr_of_eventuallyEq
    exact (eventually_ne_nhds hs).mono (fun t ht => by simp [response,ht])

end KWScalarResponse
