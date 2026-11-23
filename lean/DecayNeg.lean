import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory

namespace KWDecayNeg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal positive-side ODE; no value or derivative is prescribed at zero. -/
def Equation (lam delta : ℝ) (v g : ℝ → E) : Prop :=
  ∀ b ∈ Ioc 0 delta, HasDerivAt v ((lam / b) • v b + g b) b

/-- Truncated Lebesgue square-integral bound. These are oriented integrals with a ≤ delta. -/
def SquareBound (delta B : ℝ) (v : ℝ → E) : Prop :=
  ∀ a ∈ Ioc 0 delta, (∫ s in a..delta, ‖v s‖ ^ 2) ≤ B

theorem integrating_factor {lam b : ℝ} {v g : ℝ → E} (hb : 0 < b)
    (hv : HasDerivAt v ((lam / b) • v b + g b) b) :
    HasDerivAt (fun s => (s ^ (-lam) : ℝ) • v s) ((b ^ (-lam) : ℝ) • g b) b := by
  have hp := (Real.hasDerivAt_rpow_const (p := -lam) (Or.inl hb.ne')).smul hv
  have he : b ^ (-lam - 1) = b ^ (-lam) / b := by
    rw [Real.rpow_sub hb, Real.rpow_one]
  convert hp using 1
  rw [he, smul_add, smul_smul]
  have hc : b ^ (-lam) * (lam / b) + -lam * (b ^ (-lam) / b) = 0 := by ring
  module

variable [CompleteSpace E]

/-- Finite-cutoff variation of constants, derived from the ODE and continuity alone. -/
theorem finite_variation {lam delta a b : ℝ} {v g : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hbd : b ≤ delta)
    (hv : Equation lam delta v g) (hg : ContinuousOn g (Ioc 0 delta)) :
    (b ^ (-lam) : ℝ) • v b - (a ^ (-lam) : ℝ) • v a =
      ∫ s in a..b, (s ^ (-lam) : ℝ) • g s := by
  have hs : Icc a b ⊆ Ioc 0 delta := fun s hs => ⟨lt_of_lt_of_le ha hs.1, hs.2.trans hbd⟩
  have hp : ContinuousOn (fun s : ℝ => s ^ (-lam)) (Icc a b) :=
    continuousOn_id.rpow_const (fun s hs' => Or.inl (hs hs').1.ne')
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs'
    rw [uIcc_of_le hab] at hs'
    exact integrating_factor (hs hs').1 (hv s (hs hs'))
  · exact (hp.smul (hg.mono hs)).intervalIntegrable_of_Icc hab

/-- The forbidden homogeneous square exponent is not locally integrable. -/
theorem negative_power_not_integrable {lam delta : ℝ} (hlam : lam < -(1 / 2 : ℝ))
    (hd : 0 < delta) :
    ¬ IntegrableOn (fun s : ℝ => s ^ (2 * lam)) (Ioo 0 delta) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hd]
  linarith

/-- The integrating-factor weight has an integrable square. -/
theorem weight_square_integrable {lam delta : ℝ} (hlam : lam < -(1 / 2 : ℝ))
    (hd : 0 < delta) :
    IntegrableOn (fun s : ℝ => s ^ (-2 * lam)) (Ioo 0 delta) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hd]
  linarith

end KWDecayNeg
