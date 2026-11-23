import Mathlib.Analysis.SpecialFunctions.Integrals
/-! Job 367, card row (c) exponent receipt (L-2072984b0087), 1-D model only. Near the face `y = 0`,
`rS y = y` (Carriers268.lean:77 `rS_lo`). For the test profile `u = r^mu s` (`s` a fixed nonzero state),
the 264 (b) density is `r^(-2lam-1) (|r^mu s|^2 + |r d_y(r^mu) s|^2) = |s|^2 (1 + mu^2) r^(2(mu-lam)-1)`,
and `r^(2(mu-lam)-1)` is integrable on `(0,1)` iff `lam < mu`. This is the exponent table as kernel facts;
it is NOT a proof that the carrier element `r^mu s` lies in `XlamS` (no seam/tangential/cutoff work). -/
noncomputable section
open Set MeasureTheory

namespace KWMW367E

/-- Value term: `y^(-2lam-1) * (y^mu)^2 = y^(2(mu-lam)-1)`. -/
theorem value_exp (lam mu : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ (-2 * lam - 1) * (y ^ mu) ^ 2 = y ^ (2 * (mu - lam) - 1) := by
  rw [← Real.rpow_natCast (y ^ mu) 2, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
  congr 1; push_cast; ring

/-- Scaled-derivative term: `y * d/dy (y^mu) = mu * y^mu`, so it carries the same exponent. -/
theorem scaled_deriv (mu : ℝ) {y : ℝ} (hy : 0 < y) :
    y * (mu * y ^ (mu - 1)) = mu * y ^ mu := by
  rw [Real.rpow_sub hy, Real.rpow_one]; field_simp

theorem deriv_exp (lam mu : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ (-2 * lam - 1) * (y * (mu * y ^ (mu - 1))) ^ 2 = mu ^ 2 * y ^ (2 * (mu - lam) - 1) := by
  rw [scaled_deriv mu hy, mul_pow, ← value_exp lam mu hy]; ring

/-- Threshold row: the model density is integrable at the face iff `lam < mu`. -/
theorem model_integrable_iff (lam mu : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * (mu - lam) - 1)) (Ioo (0 : ℝ) 1) ↔ lam < mu := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
  constructor <;> intro h <;> linarith

/-- Exponent table rows: mu = lam + 1/2 (inside), mu = lam (boundary, fails), mu = lam - 1/2 (fails). -/
theorem row_inside (lam : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ (2 * ((lam + 1/2) - lam) - 1)) (Ioo (0 : ℝ) 1) :=
  (model_integrable_iff lam (lam + 1/2)).2 (by linarith)

theorem row_equal (lam : ℝ) :
    ¬ IntegrableOn (fun y : ℝ => y ^ (2 * (lam - lam) - 1)) (Ioo (0 : ℝ) 1) :=
  fun h => lt_irrefl lam ((model_integrable_iff lam lam).1 h)

theorem row_below (lam : ℝ) :
    ¬ IntegrableOn (fun y : ℝ => y ^ (2 * ((lam - 1/2) - lam) - 1)) (Ioo (0 : ℝ) 1) :=
  fun h => by have := (model_integrable_iff lam (lam - 1/2)).1 h; linarith

end KWMW367E
