/-
Packet 066 -- lane B: the realification bridge for the POSITIVE-winding finite pole rotation.

`Uc066 φ` is the complexification of the accepted finite rotation `U065 φ`, and `Phase066 φ`
is the positive phase `e^{+iφ}`.  This file proves that realifying the product
`z ↦ Uc066 φ z * e^{+iφ}` in the accepted `cat055` convention (real 24 coordinates FIRST)
is exactly the accepted realified positive mode `R065 φ`.

Nothing of the frozen data modules is redefined here; the winding sign and the coordinate
order are those frozen in `ComplexPoleData066` / `PoleRotationData065`.
-/
import ComplexPoleData066

set_option autoImplicit false

namespace KWPole066

open KWDensity055 KWPole065

/-- Realifying the positive-winding complex rotation `z ↦ U(φ)z · e^{+iφ}` gives the
accepted real rotation `R065 φ` on the concatenated `(re, im)` coordinates. -/
theorem realify_finite_phase066 (φ : ℝ) (z : Fin 24 → ℂ) :
    realify066 (fun i => Uc066 φ z i * Phase066 φ) = R065 φ (realify066 z) := by
  have hz : realify066 z = cat055 (re066 z) (im066 z) := rfl
  rw [R065, hz, fst065_cat055, snd065_cat055, realify066]
  refine cat055_congr (funext fun i => ?_) (funext fun i => ?_)
  · simp only [re066, Uc066, complexify066, Phase066_eq066, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  · simp only [im066, Uc066, complexify066, Phase066_eq066, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

end KWPole066
