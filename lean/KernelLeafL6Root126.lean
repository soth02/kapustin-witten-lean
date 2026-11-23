/-
KERNEL-LEAF-L6-ROOT-Lean (job kernel-leaf-l6-root-lean-126).
Lean twin of the accepted 089 leaf L6-ROOT (root_line_bound_6, 012 eq.(6), 086:170-174):
S2 alone gives  exp U(±a,y) ≤ √5 · a · e^M · y²  for 0 < y < a.

Objects (086:19-22).  a > 0, P(z) = z² - a², X = ℂ × (0,∞) with points (z,y).
U is the REAL scalar of 086:21 ("smooth real scalar U"), modelled as `U : ℂ → ℝ → ℝ`
(values at y ≤ 0 are unconstrained and never used).  R_± = (|z ∓ a|² + y²)^{1/2}
(011:48, 012:34, 016:15, 023:21).  The S2 hypothesis enters verbatim in the 086:22 form
  |U - log(y R_+ R_-)| ≤ M   on X
as the named hypothesis `hS2`, with R_± written inline (no new definitions).
Value type: this leaf concerns only the real scalar U; no C^24 / 24-real-component
SliceCorrection field occurs, so no complexification transfer is needed or used.
The hypothesis `a > 0` of the card is implied by `0 < y < a` and is therefore not a
separate hypothesis (a redundant named hypothesis could not pass the C2 drop control).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KernelLeafL6Root126

/-- One root at a time: if at the point (p, y) one distance is `y` and the other is
`√(4a²+y²)`, the S2 bound yields the root-line bound. -/
theorem root_line_core (a M y u : ℝ) (hy0 : 0 < y) (hya : y < a)
    (hS2pt : |u - Real.log (y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2))| ≤ M) :
    Real.exp u ≤ Real.sqrt 5 * a * Real.exp M * y ^ 2 := by
  have ha : 0 < a := hy0.trans hya
  have hs : 0 < Real.sqrt ((2 * a) ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hprod : 0 < y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2) := by positivity
  have hu : u ≤ M + Real.log (y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2)) := by
    have := (abs_le.mp hS2pt).2; linarith
  have hexp : Real.exp u ≤ Real.exp M * (y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2)) := by
    calc Real.exp u ≤ Real.exp (M + Real.log (y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2))) :=
          Real.exp_le_exp.mpr hu
      _ = Real.exp M * (y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2)) := by
          rw [Real.exp_add, Real.exp_log hprod]
  have hsq : Real.sqrt ((2 * a) ^ 2 + y ^ 2) ≤ Real.sqrt 5 * a := by
    rw [show Real.sqrt 5 * a = Real.sqrt (5 * a ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]]
    apply Real.sqrt_le_sqrt
    nlinarith
  calc Real.exp u ≤ Real.exp M * (y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2)) := hexp
    _ ≤ Real.exp M * (y * y * (Real.sqrt 5 * a)) := by
        gcongr
    _ = Real.sqrt 5 * a * Real.exp M * y ^ 2 := by ring

/-- 089 leaf L6-ROOT / 012 eq.(6): from the S2 bound in the exact 086:22 form, on both root
lines p = ±a and for 0 < y < a,  exp U(p,y) ≤ √5 · a · e^M · y². -/
theorem root_line_bound_6 (a M : ℝ) (U : ℂ → ℝ → ℝ)
    (hS2 : ∀ (z : ℂ) (y : ℝ), 0 < y →
      |U z y - Real.log (y * Real.sqrt (‖z - (a : ℂ)‖ ^ 2 + y ^ 2)
                          * Real.sqrt (‖z + (a : ℂ)‖ ^ 2 + y ^ 2))| ≤ M) :
    ∀ y : ℝ, 0 < y → y < a →
      Real.exp (U (a : ℂ) y) ≤ Real.sqrt 5 * a * Real.exp M * y ^ 2 ∧
      Real.exp (U (-(a : ℂ)) y) ≤ Real.sqrt 5 * a * Real.exp M * y ^ 2 := by
  intro y hy0 hya
  have ha : 0 < a := hy0.trans hya
  have hRy : Real.sqrt (0 ^ 2 + y ^ 2) = y := by
    rw [show (0:ℝ) ^ 2 + y ^ 2 = y ^ 2 by ring, Real.sqrt_sq hy0.le]
  have h2a : ‖(a : ℂ) + (a : ℂ)‖ = 2 * a := by
    rw [show (a : ℂ) + (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h2a' : ‖-(a : ℂ) - (a : ℂ)‖ = 2 * a := by
    rw [show -(a : ℂ) - (a : ℂ) = -((a : ℂ) + (a : ℂ)) by ring, norm_neg, h2a]
  constructor
  · apply root_line_core a M y _ hy0 hya
    have h := hS2 (a : ℂ) y hy0
    rwa [sub_self, norm_zero, h2a, hRy] at h
  · apply root_line_core a M y _ hy0 hya
    have h := hS2 (-(a : ℂ)) y hy0
    rw [h2a', neg_add_cancel, norm_zero, hRy] at h
    rwa [show y * Real.sqrt ((2 * a) ^ 2 + y ^ 2) * y = y * y * Real.sqrt ((2 * a) ^ 2 + y ^ 2)
      by ring] at h

end KernelLeafL6Root126

#print axioms KernelLeafL6Root126.root_line_core
#print axioms KernelLeafL6Root126.root_line_bound_6
