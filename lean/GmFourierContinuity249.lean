import GmOffDiagOverlap159
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false
namespace GmFourierContinuity249

/-- Helper: the reconstruction phase has modulus one. -/
theorem norm_ephase249 (r : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ‖ephase r n‖ = 1 := by
  show ‖Complex.exp
    (((Real.pi / 3 * ∑ l : Fin 3, (n l : ℝ) * r l : ℝ) : ℂ) * Complex.I)‖ = 1
  exact Complex.norm_exp_ofReal_mul_I _

/-- Helper: for fixed `n`, the phase is continuous in `r`. -/
theorem continuous_ephase249 (n : Fin 3 → ℤ) : Continuous fun r : Fin 3 → ℝ => ephase r n := by
  show Continuous fun r : Fin 3 → ℝ => Complex.exp
    (((Real.pi / 3 * ∑ l : Fin 3, (n l : ℝ) * r l : ℝ) : ℂ) * Complex.I)
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul
        (continuous_finset_sum _ fun l _ => continuous_const.mul (continuous_apply l)))).mul
      continuous_const)

theorem norm_ephase_smul249 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : Fin 3 → ℝ) (n : Fin 3 → ℤ) (v : E) :
    ‖ephase r n • v‖ = ‖v‖ := by
  rw [norm_smul, norm_ephase249, one_mul]

theorem phased_summable_of_majorant249 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (b : (Fin 3 → ℤ) → E) (u : (Fin 3 → ℤ) → ℝ)
    (hu : Summable u) (hb : ∀ n : Fin 3 → ℤ, ‖b n‖ ≤ u n) (r : Fin 3 → ℝ) :
    Summable (fun n : Fin 3 → ℤ => ephase r n • b n) := by
  refine Summable.of_norm_bounded u hu ?_
  intro n
  rw [norm_ephase_smul249]
  exact hb n

theorem continuous_F216_249 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (b : (Fin 3 → ℤ) → E) (u : (Fin 3 → ℤ) → ℝ)
    (hu : Summable u) (hb : ∀ n : Fin 3 → ℤ, ‖b n‖ ≤ u n) :
    Continuous (F216 b) := by
  have hser : Continuous fun r : Fin 3 → ℝ => ∑' n : Fin 3 → ℤ, ephase r n • b n := by
    refine continuous_tsum (u := u) (fun n => (continuous_ephase249 n).smul continuous_const) hu ?_
    intro n r
    rw [norm_ephase_smul249]
    exact hb n
  show Continuous fun r : Fin 3 → ℝ => (1 / 216 : ℂ) • ∑' n : Fin 3 → ℤ, ephase r n • b n
  exact hser.const_smul _

theorem continuous_dj249 (j : Fin 3) : Continuous (dj j) := by
  show Continuous fun r : Fin 3 → ℝ =>
    Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) - 1
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply j))).neg.mul
      continuous_const)).sub continuous_const

theorem dj_eq_zero_iff249 (j : Fin 3) (r : Fin 3 → ℝ) :
    dj j r = 0 ↔ ∃ k : ℤ, r j = 6 * (k : ℝ) := by
  show Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) - 1 = 0 ↔ _
  rw [sub_eq_zero, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h1 : ((-(Real.pi / 3 * r j) : ℝ) : ℂ) * Complex.I
        = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast at hn ⊢
      linear_combination hn
    have h2 : -(Real.pi / 3 * r j) = (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero h1)
    have h3 : Real.pi * (r j + 6 * (n : ℝ)) = 0 := by
      linear_combination (-3 : ℝ) * h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h Real.pi_ne_zero
    · push_cast
      linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [hk]
    push_cast
    ring

end GmFourierContinuity249
