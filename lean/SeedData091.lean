/-
  Packet 091 — frozen data interface for the family-I zero-mode ground-state sign.

  Indices 0,1,2 (Fin 3).  For 0 < h < 1:  s = sqrt (1 - h^2),  p = 1 - h^2,
  Gram weights g = (1,2,2), seed f = (2h, h^2, h*s).  The literal symmetric
  matrix M is the one frozen in the plan's contract table.

  Everything here is the frozen 3-coordinate expansion explicitly permitted by the
  frozen plan ("Use finite sums or a fully expanded 3-coordinate equivalent").
  No clause of Y091 assumes nonnegativity, the ground-state identity, a boundary
  limit of S, integrability of the remainder, or membership of f in the physical core.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

namespace KWFamilyI091

open Set

/-- `s = sqrt (1 - h^2)`. -/
noncomputable def sq (h : ℝ) : ℝ := Real.sqrt (1 - h ^ 2)

/-- `p = 1 - h^2`. -/
noncomputable def pw (h : ℝ) : ℝ := 1 - h ^ 2

/-- Seed coordinate 0. -/
noncomputable def f0 (h : ℝ) : ℝ := 2 * h
/-- Seed coordinate 1. -/
noncomputable def f1 (h : ℝ) : ℝ := h ^ 2
/-- Seed coordinate 2. -/
noncomputable def f2 (h : ℝ) : ℝ := h * sq h

/-- Literal matrix entry `M 0 0`. -/
noncomputable def M00 (h : ℝ) : ℝ := 2 * (1 - h ^ 2) / h ^ 2
/-- Literal matrix entry `M 1 1`. -/
noncomputable def M11 (h : ℝ) : ℝ := (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2
/-- Literal matrix entry `M 2 2`. -/
noncomputable def M22 (h : ℝ) : ℝ :=
  (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2))
/-- Literal matrix entry `M 0 1 = M 1 0`. -/
noncomputable def M01 (h : ℝ) : ℝ := -4 * h
/-- Literal matrix entry `M 0 2 = M 2 0`. -/
noncomputable def M02 (h : ℝ) : ℝ := -4 * sq h * (1 + h ^ 2) / h ^ 2
/-- Literal matrix entry `M 1 2 = M 2 1`. -/
noncomputable def M12 (h : ℝ) : ℝ := -8 * h * sq h

/-- Coordinate derivative `dy i = deriv (fun t => y t i)`. -/
noncomputable def dy (y : ℝ → (Fin 3 → ℝ)) (i : Fin 3) (h : ℝ) : ℝ :=
  deriv (fun t => y t i) h

/-- The whole signed family-I energy density, weighted sum `g = (1,2,2)`,
    all six signed matrix terms present. -/
noncomputable def E (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ :=
  pw h * (1 * (dy y 0 h) ^ 2 + 2 * (dy y 1 h) ^ 2 + 2 * (dy y 2 h) ^ 2)
    + (M00 h * (y h 0) ^ 2 + M11 h * (y h 1) ^ 2 + M22 h * (y h 2) ^ 2
        + 2 * M01 h * (y h 0) * (y h 1)
        + 2 * M02 h * (y h 0) * (y h 2)
        + 2 * M12 h * (y h 1) * (y h 2))

/-- Ground-state quotient `u i = y i / f i`. -/
noncomputable def u0 (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ := y h 0 / f0 h
/-- Ground-state quotient `u 1`. -/
noncomputable def u1 (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ := y h 1 / f1 h
/-- Ground-state quotient `u 2`. -/
noncomputable def u2 (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ := y h 2 / f2 h

/-- Derivative of the quotient `u 0`. -/
noncomputable def du0 (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ := deriv (fun t => y t 0 / f0 t) h
/-- Derivative of the quotient `u 1`. -/
noncomputable def du1 (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ := deriv (fun t => y t 1 / f1 t) h
/-- Derivative of the quotient `u 2`. -/
noncomputable def du2 (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ := deriv (fun t => y t 2 / f2 t) h

/-- The ground-state remainder: weighted squared quotient derivatives plus the
    three off-diagonal difference squares with the frozen `-M i j` factors. -/
noncomputable def R (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ :=
  (1 * pw h * (f0 h) ^ 2 * (du0 y h) ^ 2
    + 2 * pw h * (f1 h) ^ 2 * (du1 y h) ^ 2
    + 2 * pw h * (f2 h) ^ 2 * (du2 y h) ^ 2)
    + ((-M01 h) * f0 h * f1 h * (u0 y h - u1 y h) ^ 2
        + (-M02 h) * f0 h * f2 h * (u0 y h - u2 y h) ^ 2
        + (-M12 h) * f1 h * f2 h * (u1 y h - u2 y h) ^ 2)

/-- The boundary form `S`, i.e. `sum_i p * g i * (f i)' / f i * y i ^ 2`
    written as the frozen explicit rational expression. -/
noncomputable def S (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ :=
  ((1 - h ^ 2) / h) * (y h 0) ^ 2
    + (4 * (1 - h ^ 2) / h) * (y h 1) ^ 2
    + (2 * (1 - 2 * h ^ 2) / h) * (y h 2) ^ 2

/-- The explicit profile class `Y091`.  Every clause is exposed; none of them
    assumes a sign, the identity, an endpoint limit of `S`, remainder
    integrability, or any physical-core membership. -/
structure Y091 (y : ℝ → (Fin 3 → ℝ)) : Prop where
  /-- (1) each coordinate is `C^1` on the open interval -/
  smooth : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => y t i) (Ioo (0 : ℝ) 1)
  /-- (2) the profile's own collar: `y = 0` on `Ioo 0 δ` -/
  collar : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, y t i = 0
  /-- (3a) `y 0` is bounded on some left neighbourhood of 1 -/
  bdd0 : ∃ c r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t ∈ Ioo r (1 : ℝ), |y t 0| ≤ c
  /-- (3b) `y 1` is bounded on some left neighbourhood of 1 -/
  bdd1 : ∃ c r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t ∈ Ioo r (1 : ℝ), |y t 1| ≤ c
  /-- (4) `y 2 → 0` at the left pole -/
  decay2 : Filter.Tendsto (fun t => y t 2) (nhdsWithin 1 (Iio (1 : ℝ))) (nhds 0)
  /-- (5) the whole signed energy is integrable on `Ioo 0 1` -/
  integ : MeasureTheory.IntegrableOn (fun t => E y t) (Ioo (0 : ℝ) 1) MeasureTheory.volume

end KWFamilyI091
