/-
Packet 081, lane A -- the GROUP ACTION laws of the frozen pole reconstruction `KWPole066.Xi066`
on `Fin 24 -> C`:  additivity in the angle, 2*pi-periodicity, the identity at angle 0, and
complex linearity in the vector.  Nothing here re-defines `Xi066`; every statement is about the
frozen `KWPole066` data module and its accepted exponential comparison `ExpComparison066`.

Route.
  * `uc_row081` is the COMPLEX row form of the complexified finite rotation:
      Uc066 phi z i = z i + sin phi * Jc066 z i + (1 - cos phi) * Jc066 (Jc066 z) i .
    It is obtained from `Jc066_apply066` / `Jc066_re066` / `Jc066_im066` and `complex_split066`,
    i.e. purely from the frozen real/complex identification.  It makes the C-homogeneity of the
    rotation visible, which is what the phase bookkeeping in `xi_add081` needs.
  * `uc_add081` (the Rodrigues composition) is NOT proved by trigonometric algebra: it is the
    Banach-algebra one-parameter group law of the ACTUAL exponential `ExpU066`, transported
    through the accepted `expU_eq_Uc066`.
  * The phase factor is handled through `Phase066_eq066`, so no complex-exponential periodicity
    lemma is needed; only `Real.sin_add` / `Real.sin_two_pi` / `Real.cos_two_pi`.
No `sorry`, no new axiom, no `Mathlib.Tactic` blanket import.
-/
import ComplexPoleData066
import ExpComparison066

set_option autoImplicit false

namespace KWProjectionAction081

open KWPole066 KWPole065

/-! ### 1. The complex row form of the complexified finite rotation. -/

/-- COMPLEX ROW FORM.  The complexification of the accepted finite rotation `U065` is the
Rodrigues combination of the bundled complex-linear generator `Jc066`. -/
theorem uc_row081 (φ : ℝ) (z : Fin 24 → ℂ) (i : Fin 24) :
    KWPole066.Uc066 φ z i
      = z i + (Real.sin φ : ℂ) * KWPole066.Jc066 z i
        + ((1 - Real.cos φ : ℝ) : ℂ) * KWPole066.Jc066 (KWPole066.Jc066 z) i := by
  have hzi : ((KWPole066.re066 z i : ℝ) : ℂ) + Complex.I * ((KWPole066.im066 z i : ℝ) : ℂ)
      = z i := KWPole066.complex_split066 (z i)
  have hJ : KWPole066.Jc066 z i
      = ((KWPole065.J065 (KWPole066.re066 z) i : ℝ) : ℂ)
        + Complex.I * ((KWPole065.J065 (KWPole066.im066 z) i : ℝ) : ℂ) := by
    rw [KWPole066.Jc066_apply066]; rfl
  have hJJ : KWPole066.Jc066 (KWPole066.Jc066 z) i
      = ((KWPole065.J065 (KWPole065.J065 (KWPole066.re066 z)) i : ℝ) : ℂ)
        + Complex.I * ((KWPole065.J065 (KWPole065.J065 (KWPole066.im066 z)) i : ℝ) : ℂ) := by
    rw [KWPole066.Jc066_apply066, KWPole066.Jc066_re066, KWPole066.Jc066_im066]; rfl
  rw [hJ, hJJ, ← hzi]
  show ((KWPole065.U065 φ (KWPole066.re066 z) i : ℝ) : ℂ)
      + Complex.I * ((KWPole065.U065 φ (KWPole066.im066 z) i : ℝ) : ℂ) = _
  simp only [KWPole065.U065]
  push_cast
  ring

/-! ### 2. Complex homogeneity and additivity of the rotation in the vector. -/

theorem uc_smul081 (φ : ℝ) (c : ℂ) (w : Fin 24 → ℂ) :
    KWPole066.Uc066 φ (c • w) = c • KWPole066.Uc066 φ w := by
  funext i
  simp only [uc_row081, KWPole066.Jc066_smul_complex066, Pi.smul_apply, smul_eq_mul]
  ring

theorem uc_linear081 (φ : ℝ) (c : ℂ) (u v : Fin 24 → ℂ) :
    KWPole066.Uc066 φ (c • u + v) = c • KWPole066.Uc066 φ u + KWPole066.Uc066 φ v := by
  funext i
  simp only [uc_row081, map_add, KWPole066.Jc066_smul_complex066, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-! ### 3. The one-parameter group law, from the ACTUAL Banach-algebra exponential. -/

theorem uc_add081 (a b : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Uc066 (a + b) z = KWPole066.Uc066 a (KWPole066.Uc066 b z) := by
  have hcom : Commute (a • KWPole066.Jc066) (b • KWPole066.Jc066) := by
    have hmul : (a • KWPole066.Jc066) * (b • KWPole066.Jc066)
        = (b • KWPole066.Jc066) * (a • KWPole066.Jc066) := by
      ext z
      simp [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul, smul_smul,
        mul_comm]
      ring
    exact hmul
  have hsmul : (a + b) • KWPole066.Jc066
      = a • KWPole066.Jc066 + b • KWPole066.Jc066 := by
    ext z
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, add_smul]
  calc KWPole066.Uc066 (a + b) z
      = KWPole066.ExpU066 (a + b) z := (KWPole066.expU_eq_Uc066 _ _).symm
    _ = (NormedSpace.exp ℝ ((a + b) • KWPole066.Jc066)) z := rfl
    _ = (NormedSpace.exp ℝ (a • KWPole066.Jc066) * NormedSpace.exp ℝ (b • KWPole066.Jc066)) z := by
        rw [hsmul, NormedSpace.exp_add_of_commute hcom]
    _ = (NormedSpace.exp ℝ (a • KWPole066.Jc066)) ((NormedSpace.exp ℝ (b • KWPole066.Jc066)) z) := rfl
    _ = KWPole066.ExpU066 a (KWPole066.ExpU066 b z) := rfl
    _ = KWPole066.Uc066 a (KWPole066.Uc066 b z) := by
        rw [KWPole066.expU_eq_Uc066, KWPole066.expU_eq_Uc066]

theorem uc_periodic081 (a : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Uc066 (a + 2 * Real.pi) z = KWPole066.Uc066 a z := by
  have hs : Real.sin (a + 2 * Real.pi) = Real.sin a := by
    simp [Real.sin_add, Real.sin_two_pi, Real.cos_two_pi]
  have hc : Real.cos (a + 2 * Real.pi) = Real.cos a := by
    simp [Real.cos_add, Real.sin_two_pi, Real.cos_two_pi]
  funext i
  rw [uc_row081, uc_row081, hs, hc]

/-! ### 4. The phase factor. -/

theorem phase_zero081 : KWPole066.Phase066 0 = 1 := by
  rw [KWPole066.Phase066_eq066]; simp

theorem phase_add081 (a b : ℝ) :
    KWPole066.Phase066 (a + b) = KWPole066.Phase066 a * KWPole066.Phase066 b := by
  have hsplit : ((a + b : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + (b : ℂ) * Complex.I := by
    push_cast; ring
  rw [KWPole066.Phase066, KWPole066.Phase066, KWPole066.Phase066, hsplit, Complex.exp_add]

theorem phase_periodic081 (a : ℝ) :
    KWPole066.Phase066 (a + 2 * Real.pi) = KWPole066.Phase066 a := by
  have hs : Real.sin (a + 2 * Real.pi) = Real.sin a := by
    simp [Real.sin_add, Real.sin_two_pi, Real.cos_two_pi]
  have hc : Real.cos (a + 2 * Real.pi) = Real.cos a := by
    simp [Real.cos_add, Real.sin_two_pi, Real.cos_two_pi]
  rw [KWPole066.Phase066_eq066, KWPole066.Phase066_eq066, hs, hc]

/-! ### 5. The four action laws. -/

theorem xi_smul081 (a : ℝ) (c : ℂ) (w : Fin 24 → ℂ) :
    KWPole066.Xi066 a (c • w) = c • KWPole066.Xi066 a w := by
  funext i
  simp only [KWPole066.Xi066_eq_finite066, uc_smul081, Pi.smul_apply, smul_eq_mul]
  ring

theorem xi_add081 (a b : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Xi066 (a + b) z = KWPole066.Xi066 a (KWPole066.Xi066 b z) := by
  have hb : KWPole066.Xi066 b z = KWPole066.Phase066 b • KWPole066.Uc066 b z := by
    funext i
    simp only [KWPole066.Xi066_eq_finite066, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hb, xi_smul081]
  funext i
  simp only [KWPole066.Xi066_eq_finite066, uc_add081, phase_add081, Pi.smul_apply, smul_eq_mul]
  ring

theorem xi_periodic081 (a : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Xi066 (a + 2 * Real.pi) z = KWPole066.Xi066 a z := by
  funext i
  simp only [KWPole066.Xi066_eq_finite066, uc_periodic081, phase_periodic081]

theorem xi_zero081 (z : Fin 24 → ℂ) : KWPole066.Xi066 0 z = z := by
  funext i
  simp only [KWPole066.Xi066_eq_finite066, KWPole066.Uc066_zero066, phase_zero081, mul_one]

theorem xi_complex_linear081 (a : ℝ) (c : ℂ) (u v : Fin 24 → ℂ) :
    KWPole066.Xi066 a (c • u + v) = c • KWPole066.Xi066 a u + KWPole066.Xi066 a v := by
  funext i
  simp only [KWPole066.Xi066_eq_finite066, uc_linear081, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end KWProjectionAction081
