/-
Packet 080, helper lane B -- the LITERAL action of the accepted charge-one rotation
`KWPole066.Xi066` on the complex 24-vector supported at slot 3 only, plus the matching
scalar rotation identity for `KWActual070.rot070`.

Nothing is redefined here.  `Xi066`, `KWPole065.U065` and `KWPole065.J065` are consumed
exactly as accepted; the bridge from the real Banach-algebra exponential to the finite
rotation is the accepted `KWPole066.Xi066_eq_finite066`.

The whole content is the observation that slot 3 is in the KERNEL of the literal sparse
generator table `J065` -- rows of that table read only the input slots
0,1,2,9,10,11,12,13,14,21,22,23 -- so the finite rotation `U065` fixes the slot-3 vector
and `Xi066` acts on it by the PURE POSITIVE phase `Phase066`.  That kernel fact is proved
from the actual table by `fin_cases` over all 24 rows, never assumed.
-/
import ExpComparison066
import ActualTraceData070

set_option autoImplicit false

noncomputable section

namespace KWSlot080

/-- the complex 24-vector supported at slot 3 only -/
noncomputable def e3080 (c : ℂ) : Fin 24 → ℂ := fun j => if j = 3 then c else 0

@[simp] theorem e3080_three (c : ℂ) : e3080 c 3 = c := by
  simp [e3080]

theorem e3080_of_ne (c : ℂ) {j : Fin 24} (h : j ≠ 3) : e3080 c j = 0 := by
  simp [e3080, h]

/-! ### 1. Slot 3 is in the kernel of the literal generator table. -/

/-- Every one of the 24 rows of the actual sparse table `J065` reads an input slot
different from 3, so the generator annihilates the real part of the slot-3 vector.
Proved by exhausting all 24 rows of the accepted table. -/
theorem J065_e3080_re (c : ℂ) :
    KWPole065.J065 (KWPole066.re066 (e3080 c)) = 0 := by
  funext a
  fin_cases a <;>
    simp [KWPole065.J065, KWPole066.re066, e3080]

/-- The imaginary analogue. -/
theorem J065_e3080_im (c : ℂ) :
    KWPole065.J065 (KWPole066.im066 (e3080 c)) = 0 := by
  funext a
  fin_cases a <;>
    simp [KWPole065.J065, KWPole066.im066, e3080]

/-- The literal table annihilates the zero vector (used for the `J^2` term). -/
theorem J065_zero080 : KWPole065.J065 (0 : Fin 24 → ℝ) = 0 := by
  funext a
  fin_cases a <;> simp [KWPole065.J065]

/-! ### 2. The accepted finite rotation fixes the slot-3 vector. -/

theorem U065_e3080_re (φ : ℝ) (c : ℂ) :
    KWPole065.U065 φ (KWPole066.re066 (e3080 c)) = KWPole066.re066 (e3080 c) := by
  funext i
  simp only [KWPole065.U065, J065_e3080_re, J065_zero080, Pi.zero_apply,
    mul_zero, add_zero]

theorem U065_e3080_im (φ : ℝ) (c : ℂ) :
    KWPole065.U065 φ (KWPole066.im066 (e3080 c)) = KWPole066.im066 (e3080 c) := by
  funext i
  simp only [KWPole065.U065, J065_e3080_im, J065_zero080, Pi.zero_apply,
    mul_zero, add_zero]

/-- The complexified finite rotation fixes the slot-3 vector, for every real angle. -/
theorem Uc066_e3080 (φ : ℝ) (c : ℂ) :
    KWPole066.Uc066 φ (e3080 c) = e3080 c := by
  simp only [KWPole066.Uc066, U065_e3080_re, U065_e3080_im,
    KWPole066.complexify066_re_im066]

/-! ### 3. The actual `Xi066` action: the pure positive phase. -/

/-- **Delivered clause 1.**  The ACTUAL accepted charge-one rotation acts on the slot-3
vector by multiplication by the positive phase, at every real angle and every complex
amplitude, on all 24 slots. -/
theorem Xi066_e3080 (φ : ℝ) (c : ℂ) :
    KWPole066.Xi066 φ (e3080 c) = e3080 (c * KWPole066.Phase066 φ) := by
  rw [KWPole066.Xi066_eq_finite066]
  funext j
  show KWPole066.Uc066 φ (e3080 c) j * KWPole066.Phase066 φ
      = e3080 (c * KWPole066.Phase066 φ) j
  rw [Uc066_e3080]
  by_cases h : j = 3
  · simp [h]
  · simp [e3080_of_ne _ h]

/-! ### 4. The matching scalar rotation identity. -/

/-- **Delivered clause 2.**  The literal spatial rotation `rot070` acts on the complex
combination of the first two coordinates by the SAME positive phase `Phase066`. -/
theorem rotCoord080 (φ : ℝ) (w : KWA3StaticSlices.SpatialPoint) :
    ((KWActual070.rot070 φ w 0 : ℝ) : ℂ) + Complex.I * ((KWActual070.rot070 φ w 1 : ℝ) : ℂ)
      = KWPole066.Phase066 φ * (((w 0 : ℝ) : ℂ) + Complex.I * ((w 1 : ℝ) : ℂ)) := by
  rw [KWActual070.rot070_zero, KWActual070.rot070_one, KWPole066.Phase066_eq066]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (-(Real.sin φ : ℂ) * ((w 1 : ℝ) : ℂ)) * Complex.I_sq

/-! ### 5. Quarter-turn orientation fixture. -/

/-- **Delivered clause 3.**  The discriminating sign fixture: a quarter turn multiplies
the slot-3 amplitude by `+I`, not by `-I`. -/
theorem Xi066_e3080_quarter (c : ℂ) :
    KWPole066.Xi066 (Real.pi / 2) (e3080 c) 3 = c * Complex.I := by
  rw [Xi066_e3080]
  simp [KWPole066.Phase066_eq066, Real.cos_pi_div_two, Real.sin_pi_div_two]

end KWSlot080
