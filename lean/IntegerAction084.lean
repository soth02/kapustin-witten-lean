/-
Packet 084, lane A -- the ACTION LAWS of the frozen integer-winding fibre action
`KWInteger084.Xi084` together with the scalar CHARACTER INTEGRAL on the frozen
window `0..2*pi`.

Nothing here re-defines `Xi084`; every statement is about the frozen data module
`IntegerData084` and the accepted 066/081/083 rotation-and-phase API.

Route.
  * `Xi084 m t X i = Uc066 t X i * Phase066 (m * t)` is definitional (`xi084_apply`);
    the integer `m` sits ONLY in the scalar phase, so every action law reduces to
    the accepted 081 laws of `Uc066` (`uc_add081`, `uc_periodic081`, `uc_smul081`,
    `uc_linear081`) together with the accepted 081 laws of `Phase066`
    (`phase_zero081`, `phase_add081`) and, for the period, the Mathlib character
    identity `Complex.exp_int_mul_two_pi_mul_I`.
  * the character integral is the Mathlib primitive `integral_exp_mul_complex`
    for `c = m * I \ne 0`, plus `Complex.exp_int_mul_two_pi_mul_I` at the endpoint.
No `sorry`, no new axiom, no `Mathlib.Tactic` blanket import.
-/
import IntegerData084
import ProjectionAction081
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false

noncomputable section

namespace KWAction084

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ### 0. The definitional slot form. -/

/-- The slot form of the frozen integer action: the physical finite rotation at the
ORIGINAL angle, times the scalar winding phase. -/
theorem xi084_apply (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) (i : Fin 24) :
    Xi084 m θ X i = KWPole066.Uc066 θ X i * KWPole066.Phase066 ((m : ℝ) * θ) := rfl

/-- The scalar form of the action: a phase multiple of the accepted finite rotation. -/
theorem xi084_eq_smul (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) :
    Xi084 m θ X = KWPole066.Phase066 ((m : ℝ) * θ) • KWPole066.Uc066 θ X := by
  funext i
  simp only [xi084_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 1. A1-A4: the group action laws. -/

/-- **A1.**  The one-parameter group law at every integer winding. -/
theorem xi084_add (m : ℤ) (θ φ : ℝ) (X : Fin 24 → ℂ) :
    Xi084 m θ (Xi084 m φ X) = Xi084 m (θ + φ) X := by
  rw [xi084_eq_smul m φ X]
  funext i
  simp only [xi084_apply, KWProjectionAction081.uc_smul081, Pi.smul_apply, smul_eq_mul]
  rw [KWProjectionAction081.uc_add081]
  have hp : (m : ℝ) * (θ + φ) = (m : ℝ) * φ + (m : ℝ) * θ := by ring
  rw [hp, KWProjectionAction081.phase_add081]
  ring

/-- **A2.**  Angle `0` acts as the identity at every integer winding. -/
theorem xi084_zero (m : ℤ) (X : Fin 24 → ℂ) : Xi084 m 0 X = X := by
  funext i
  simp only [xi084_apply, KWPole066.Uc066_zero066, mul_zero,
    KWProjectionAction081.phase_zero081, mul_one]

/-- **A3.**  The inverse law. -/
theorem xi084_inv (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) :
    Xi084 m (-θ) (Xi084 m θ X) = X := by
  have hz : -θ + θ = 0 := by ring
  rw [xi084_add, hz, xi084_zero]

/-- **A4.**  `2*pi`-periodicity: this is where `m` being an INTEGER is used. -/
theorem xi084_periodic (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) :
    Xi084 m (θ + 2 * Real.pi) X = Xi084 m θ X := by
  have hph : KWPole066.Phase066 ((m : ℝ) * (2 * Real.pi)) = 1 := by
    rw [KWPole066.Phase066]
    have hc : (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
        = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hc]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hp : (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + (m : ℝ) * (2 * Real.pi) := by ring
  funext i
  simp only [xi084_apply, KWProjectionAction081.uc_periodic081, hp,
    KWProjectionAction081.phase_add081, hph, mul_one]

/-! ### 2. A5: complex linearity in the fibre vector. -/

/-- **A5a.**  Additivity in the vector. -/
theorem xi084_add_vec (m : ℤ) (θ : ℝ) (u v : Fin 24 → ℂ) :
    Xi084 m θ (u + v) = Xi084 m θ u + Xi084 m θ v := by
  have h := KWProjectionAction081.uc_linear081 θ (1 : ℂ) u v
  simp only [one_smul] at h
  funext i
  simp only [xi084_apply, h, Pi.add_apply]
  ring

/-- **A5b.**  Complex homogeneity in the vector. -/
theorem xi084_smul (m : ℤ) (θ : ℝ) (c : ℂ) (X : Fin 24 → ℂ) :
    Xi084 m θ (c • X) = c • Xi084 m θ X := by
  funext i
  simp only [xi084_apply, KWProjectionAction081.uc_smul081, Pi.smul_apply, smul_eq_mul]
  ring

/-- **A5c.**  The combined complex-linear form. -/
theorem xi084_complex_linear (m : ℤ) (θ : ℝ) (c : ℂ) (u v : Fin 24 → ℂ) :
    Xi084 m θ (c • u + v) = c • Xi084 m θ u + Xi084 m θ v := by
  rw [xi084_add_vec, xi084_smul]

/-! ### 3. A6: joint continuity. -/

/-- Continuity of the accepted complexified finite rotation in both arguments,
through the ACTUAL Banach-algebra exponential. -/
theorem continuous_uc084 {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {g : X → Fin 24 → ℂ} (ha : Continuous a) (hg : Continuous g) :
    Continuous fun x => KWPole066.Uc066 (a x) (g x) := by
  have hE : Continuous fun x : X => NormedSpace.exp ℝ (a x • KWPole066.Jc066) :=
    NormedSpace.exp_continuous.comp (ha.smul continuous_const)
  have h := hE.clm_apply hg
  simpa only [← KWPole066.expU_eq_Uc066, KWPole066.ExpU066] using h

/-- Continuity of the scalar winding phase. -/
theorem continuous_phase084 {X : Type*} [TopologicalSpace X] (m : ℤ) {a : X → ℝ}
    (ha : Continuous a) : Continuous fun x => KWPole066.Phase066 ((m : ℝ) * a x) := by
  simp only [KWPole066.Phase066]
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul ha)).mul continuous_const)

/-- **A6.**  Joint continuity of the integer action. -/
theorem continuous_xi084 {X : Type*} [TopologicalSpace X] (m : ℤ) {a : X → ℝ}
    {g : X → Fin 24 → ℂ} (ha : Continuous a) (hg : Continuous g) :
    Continuous fun x => Xi084 m (a x) (g x) := by
  refine continuous_pi fun i => ?_
  simp only [xi084_apply]
  exact ((continuous_apply i).comp (continuous_uc084 ha hg)).mul (continuous_phase084 m ha)

/-! ### 4. A7: the two accepted specialisations. -/

/-- **A7a.**  Winding `1` is literally the accepted 066/082 pole reconstruction. -/
theorem xi084_one (θ : ℝ) (X : Fin 24 → ℂ) : Xi084 1 θ X = KWPole066.Xi066 θ X := by
  rw [KWPole066.Xi066_eq_finite066]
  funext i
  simp only [xi084_apply, Int.cast_one, one_mul]

/-- **A7b.**  Winding `-1` is literally the accepted 083 opposite action. -/
theorem xi084_negOne (θ : ℝ) (X : Fin 24 → ℂ) :
    Xi084 (-1) θ X = KWOpposite083.XiMinus083 θ X := by
  funext i
  simp only [xi084_apply, KWOpposite083.XiMinus083, Int.cast_neg, Int.cast_one, neg_mul, one_mul]

/-! ### 5. A8-A9: the scalar character on the frozen window. -/

/-- The winding character is continuous. -/
theorem continuous_character084 (k : ℤ) :
    Continuous fun θ : ℝ => KWPole066.Phase066 ((k : ℝ) * θ) := by
  simp only [KWPole066.Phase066]
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

/-- **A8.**  The winding character is interval integrable on the frozen window. -/
theorem character_integrable084 (k : ℤ) :
    IntervalIntegrable (fun θ : ℝ => KWPole066.Phase066 ((k : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_character084 k).intervalIntegrable 0 (2 * Real.pi)

/-- **A9.**  The character integral on the frozen window, for EVERY integer `k`
(including every negative `k`): it is `2*pi` at `k = 0` and `0` otherwise. -/
theorem character_integral084 (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), KWPole066.Phase066 ((k : ℝ) * θ))
      = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    have h1 : (fun θ : ℝ => KWPole066.Phase066 (((0 : ℤ) : ℝ) * θ)) = fun _ : ℝ => (1 : ℂ) := by
      funext θ
      have hz : (((0 : ℤ) : ℝ) * θ) = 0 := by push_cast; ring
      rw [hz, KWProjectionAction081.phase_zero081]
    rw [h1, if_pos rfl, intervalIntegral.integral_const, sub_zero]
    simp only [Complex.real_smul, mul_one]
    push_cast
    ring
  · have hcne : ((k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hrw : (fun θ : ℝ => KWPole066.Phase066 ((k : ℝ) * θ))
        = fun θ : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) := by
      funext θ
      rw [KWPole066.Phase066]
      congr 1
      push_cast
      ring
    have hb : Complex.exp (((k : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have h2 : ((k : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [h2]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [if_neg hk, hrw, integral_exp_mul_complex hcne, hb]
    simp

end KWAction084

#print axioms KWAction084.xi084_add
#print axioms KWAction084.xi084_zero
#print axioms KWAction084.xi084_inv
#print axioms KWAction084.xi084_periodic
#print axioms KWAction084.xi084_add_vec
#print axioms KWAction084.xi084_smul
#print axioms KWAction084.continuous_xi084
#print axioms KWAction084.xi084_one
#print axioms KWAction084.xi084_negOne
#print axioms KWAction084.character_integrable084
#print axioms KWAction084.character_integral084
