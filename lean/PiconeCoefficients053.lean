/-
Packet 053 -- frozen coefficient interface for the derivative-weight (Picone) identity.

This module is the SHARED FROZEN INTERFACE for packet 053.  It fixes, once, the
three actual coefficient functions of the KW angular mode problem in rational
form, together with the named building blocks of the identity

    p * (z')^2 = p * (z' - alpha*z)^2 + lambda * z^2 + (beta * z^2)'

so that the two implementation lanes and the parent capstone all talk about the
same functions.  Nothing here is proved about the identity itself; the algebraic
side conditions and the domain positivity facts live here because both lanes need
them.  All definitions are `noncomputable` (real division).
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

namespace KWPicone053

/-- The weight `p(h) = 1 - h^2`. -/
noncomputable def p053 (h : ℝ) : ℝ := 1 - h ^ 2

/-- The logarithmic-derivative shift `alpha(k,h) = 1/h - k*h/(1-h^2)`. -/
noncomputable def alpha053 (k h : ℝ) : ℝ := 1 / h - k * h / (1 - h ^ 2)

/-- The boundary weight `beta(k,h) = (1-h^2)/h - k*h`. -/
noncomputable def beta053 (k h : ℝ) : ℝ := (1 - h ^ 2) / h - k * h

/-- The potential `lambda(k,h) = (k+1)(k+2) - k^2/(1-h^2)`. -/
noncomputable def lambda053 (k h : ℝ) : ℝ := (k + 1) * (k + 2) - k ^ 2 / (1 - h ^ 2)

/-- The (claimed) derivative of `beta053 k` in `h`: `-(1/h^2) - 1 - k`.
    Lane A proves this really is `HasDerivAt (beta053 k) (betaDeriv053 k h) h`. -/
noncomputable def betaDeriv053 (k h : ℝ) : ℝ := -(1 / h ^ 2) - 1 - k

/-! ### Named pieces of the displayed identity.

`z` is the profile and `zd` is its derivative *as a function*; every statement in
this packet supplies `HasDerivAt z (zd h) h`, so `zd` is never an unrelated jet. -/

/-- Derivative energy density `p * (z')^2`. -/
noncomputable def energy053 (z zd : ℝ → ℝ) (h : ℝ) : ℝ := p053 h * (zd h) ^ 2

/-- Residual density `p * (z' - alpha*z)^2 + lambda * z^2`. -/
noncomputable def residual053 (k : ℝ) (z zd : ℝ → ℝ) (h : ℝ) : ℝ :=
  p053 h * (zd h - alpha053 k h * z h) ^ 2 + lambda053 k h * (z h) ^ 2

/-- Boundary function `beta * z^2` (the thing that is differentiated). -/
noncomputable def boundary053 (k : ℝ) (z : ℝ → ℝ) (h : ℝ) : ℝ := beta053 k h * (z h) ^ 2

/-- The ordinary derivative of `boundary053`, with its factor two:
    `beta' * z^2 + beta * (2 * z * z')`. -/
noncomputable def boundaryDeriv053 (k : ℝ) (z zd : ℝ → ℝ) (h : ℝ) : ℝ :=
  betaDeriv053 k h * (z h) ^ 2 + beta053 k h * (2 * z h * zd h)

/-! ### Domain side conditions on `0 < h < 1`. -/

theorem h_ne_zero053 {h : ℝ} (h0 : 0 < h) : h ≠ 0 := ne_of_gt h0

theorem p053_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < p053 h := by
  have : h ^ 2 < 1 := by nlinarith
  simpa [p053] using this

theorem p053_ne_zero {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : (1 : ℝ) - h ^ 2 ≠ 0 := by
  have := p053_pos h0 h1
  simp only [p053] at this
  exact ne_of_gt this

/-! ### The two algebraic facts the identity rests on. -/

/-- `p * alpha = beta` on `0 < h < 1`. -/
theorem p_mul_alpha053 {k h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 k h = beta053 k h := by
  have hh : h ≠ 0 := h_ne_zero053 h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := p053_ne_zero h0 h1
  field_simp [p053, alpha053, beta053]
  ring

/-- The Riccati relation `p * alpha^2 + lambda + beta' = 0` on `0 < h < 1`. -/
theorem riccati053 {k h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 k h ^ 2 + lambda053 k h + betaDeriv053 k h = 0 := by
  have hh : h ≠ 0 := h_ne_zero053 h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := p053_ne_zero h0 h1
  field_simp [p053, alpha053, lambda053, betaDeriv053]
  ring

/-! ### The three actual coefficient instantiations (k = 0, 1, 2), stated literally. -/

theorem riccati053_zero {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 0 h ^ 2 + lambda053 0 h + betaDeriv053 0 h = 0 :=
  riccati053 h0 h1

theorem riccati053_one {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 1 h ^ 2 + lambda053 1 h + betaDeriv053 1 h = 0 :=
  riccati053 h0 h1

theorem riccati053_two {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 2 h ^ 2 + lambda053 2 h + betaDeriv053 2 h = 0 :=
  riccati053 h0 h1

theorem p_mul_alpha053_zero {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 0 h = beta053 0 h := p_mul_alpha053 h0 h1

theorem p_mul_alpha053_one {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 1 h = beta053 1 h := p_mul_alpha053 h0 h1

theorem p_mul_alpha053_two {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    p053 h * alpha053 2 h = beta053 2 h := p_mul_alpha053 h0 h1

end KWPicone053
