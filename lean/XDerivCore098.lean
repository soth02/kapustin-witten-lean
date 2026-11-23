/-
Packet 098, lane C part 2 -- the ACTUAL `X` derivative.

`S096 = -X' + Y - Yᵀ + Z` carries a genuine `deriv` along the square-root curve.
The accepted universal identity `KWCoupAll097X.X096_eq_Xtab097` holds on the whole
open interval `(-1,1)`, so the actual `X` entry agrees with the frozen table on a
NEIGHBOURHOOD of every interior height; derivative uniqueness then transports the
table derivative to the actual one.  No derivative predicate is assumed.

`Xtab097N` has only four distinct formulas (parsed, not guessed):
  -h^2/s + 1/s  |  h  |  -h  |  h^2/s - 1/s
and `dXtab097N` the four matching ones.  Each is proved once here.
-/
import CouplingXAll097
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWXDeriv098

open KWPhysK2096 KWSparse097

/-- The actual radius curve is differentiable on `(-1,1)`. -/
theorem hasDerivAt_sqrt098 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-h / Real.sqrt (1 - h ^ 2)) h := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2:ℝ) * h) h := by
    have hq := (hasDerivAt_pow 2 h).const_sub (1 : ℝ)
    convert hq using 1; simp
  have hd := hbase.sqrt (ne_of_gt hp)
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  convert hd using 1
  field_simp
  ring

/-- Shape 1 of the frozen `Xtab097N`, in closed form. -/
theorem xshape1 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => -t ^ 2 / Real.sqrt (1 - t ^ 2) + (1 : ℝ) / Real.sqrt (1 - t ^ 2))
      (-h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 - (2 : ℝ) * h / Real.sqrt (1 - h ^ 2)
        + h / Real.sqrt (1 - h ^ 2) ^ 3) h := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  have hval : ∀ t : ℝ, -1 < t → t < 1 →
      -t ^ 2 / Real.sqrt (1 - t ^ 2) + (1 : ℝ) / Real.sqrt (1 - t ^ 2)
        = Real.sqrt (1 - t ^ 2) := by
    intro t ht0 ht1
    have htp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
    have hts : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htp)
    have htsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
      Real.mul_self_sqrt htp.le
    field_simp
    linarith [htsq]
  have hbase := hasDerivAt_sqrt098 h0 h1
  have hpne : (1 - h ^ 2) ≠ 0 := ne_of_gt hp
  have e3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    rw [pow_succ, hsq]
  have hval' : (-h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 - (2 : ℝ) * h / Real.sqrt (1 - h ^ 2)
        + h / Real.sqrt (1 - h ^ 2) ^ 3) = -h / Real.sqrt (1 - h ^ 2) := by
    rw [e3]
    field_simp
    try ring
  rw [hval']
  exact hbase.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds h0 h1) (fun t ht => hval t ht.1 ht.2))

/-- Shape 4 is the negative of shape 1. -/
theorem xshape4 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => t ^ 2 / Real.sqrt (1 - t ^ 2) - (1 : ℝ) / Real.sqrt (1 - t ^ 2))
      (h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 + (2 : ℝ) * h / Real.sqrt (1 - h ^ 2)
        - h / Real.sqrt (1 - h ^ 2) ^ 3) h := by
  have h1' := (xshape1 h0 h1).neg
  have hf : (fun t : ℝ => t ^ 2 / Real.sqrt (1 - t ^ 2) - (1 : ℝ) / Real.sqrt (1 - t ^ 2))
      = (fun t : ℝ => -(-t ^ 2 / Real.sqrt (1 - t ^ 2) + (1 : ℝ) / Real.sqrt (1 - t ^ 2))) := by
    funext t; ring
  rw [hf]
  convert h1' using 1
  ring

/-- Shape 2: the identity entry. -/
theorem xshape2 {h : ℝ} : HasDerivAt (fun t : ℝ => t) (1 : ℝ) h := hasDerivAt_id h

/-- Shape 3: the negated identity entry. -/
theorem xshape3 {h : ℝ} : HasDerivAt (fun t : ℝ => -t) (-(1 : ℝ)) h := (hasDerivAt_id h).neg

/-- Zero entries. -/
theorem xshape0 {h : ℝ} : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ) h := hasDerivAt_const h 0

/-- **Transport.**  Given the table derivative at `(i,j)`, the ACTUAL `X` entry has
that derivative, by the accepted universal identity on `(-1,1)`. -/
theorem deriv_X096_of_table {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (i j : Fin 24)
    (hd : HasDerivAt (fun t : ℝ => Xtab097 t i j) (dXtab097 h i j) h) :
    deriv (fun t : ℝ => X096 t i j) h = dXtab097 h i j := by
  have hev : (fun t : ℝ => X096 t i j) =ᶠ[nhds h] (fun t : ℝ => Xtab097 t i j) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact KWCoupAll097X.X096_eq_Xtab097 ht.1 ht.2 i j
  exact (hd.congr_of_eventuallyEq hev).deriv

end KWXDeriv098
