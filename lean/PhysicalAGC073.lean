import Interface073

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace KWLaneB073

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ### Slotwise structural lemmas (all `rfl` or literal sum expansion) -/

theorem smulApply073 (c : ℝ) (y : ValueVec) (t : Slot) : (c • y) t = c * y t := rfl

theorem addApply073 (y z : ValueVec) (t : Slot) : (y + z) t = y t + z t := rfl

/-- The eight-term expansion of a `formAct` applied to a lifted flat vector. -/
theorem rowExpand073 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) (t : Slot) :
    formAct M (lift073 x) t
      = M (formIdx (t.1, t.2.1)) (formIdx (0, 0)) * x (slotIdx070 (0, 0, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 1)) * x (slotIdx070 (0, 1, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 2)) * x (slotIdx070 (0, 2, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 3)) * x (slotIdx070 (0, 3, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 0)) * x (slotIdx070 (1, 0, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 1)) * x (slotIdx070 (1, 1, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 2)) * x (slotIdx070 (1, 2, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 3)) * x (slotIdx070 (1, 3, t.2.2)) := by
  simp only [formAct_apply, lift073_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_four]
  ring

/-- `gammaFiber` at a slot is the three-term weighted sum of `formAct` rows. -/
theorem gammaRow073 (n : EuclideanSpace ℝ (Fin 3)) (y : ValueVec) (t : Slot) :
    gammaFiber n y t = n 0 * formAct (K 0) y t + n 1 * formAct (K 1) y t
      + n 2 * formAct (K 2) y t := by
  simp only [gammaFiber, Fin.sum_univ_three, addApply073, smulApply073]

/-! ### Target 1: the azimuthal map is the `K 1` form action -/

theorem Cphi055_physical073 (h s : ℝ) (hh : 0 < h) (hs : 0 < s)
    (hs2 : s ^ 2 = 1 - h ^ 2) (x : Fin 24 → ℝ) :
    lift073 (KWDensity055.Cphi055 h s x)
      = s⁻¹ • KWAngularOperator.formAct (KWAngularOperator.K 1) (lift073 x) := by
  rw [lift073_eq_iff]
  intro j
  fin_cases j
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 6 = s⁻¹ * (0 * x 0 + 0 * x 3 + 1 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 7 = s⁻¹ * (0 * x 1 + 0 * x 4 + 1 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 8 = s⁻¹ * (0 * x 2 + 0 * x 5 + 1 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 21 = s⁻¹ * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 1 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 22 = s⁻¹ * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 1 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 23 = s⁻¹ * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 1 * x 23)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 0 = s⁻¹ * ((-1) * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 1 = s⁻¹ * ((-1) * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 2 = s⁻¹ * ((-1) * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 15 = s⁻¹ * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + (-1) * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 16 = s⁻¹ * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + (-1) * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 17 = s⁻¹ * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + (-1) * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 18 = s⁻¹ * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 1 * x 18 + 0 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 19 = s⁻¹ * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 1 * x 19 + 0 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 20 = s⁻¹ * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 1 * x 20 + 0 * x 23)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 9 = s⁻¹ * (0 * x 0 + 0 * x 3 + 0 * x 6 + 1 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 10 = s⁻¹ * (0 * x 1 + 0 * x 4 + 0 * x 7 + 1 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((1 : ℝ) / (s)) * x 11 = s⁻¹ * (0 * x 2 + 0 * x 5 + 0 * x 8 + 1 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 12 = s⁻¹ * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + (-1) * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 13 = s⁻¹ * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + (-1) * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 14 = s⁻¹ * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + (-1) * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 3 = s⁻¹ * (0 * x 0 + (-1) * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 4 = s⁻¹ * (0 * x 1 + (-1) * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [smulApply073, rowExpand073]
    show ((-1 : ℝ) / (s)) * x 5 = s⁻¹ * (0 * x 2 + (-1) * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring

/-! ### Target 2: the meridian map is the `-(h s) K 0 + s^2 K 2` form action -/

theorem A055_physical073 (h s : ℝ) (hh : 0 < h) (hs : 0 < s)
    (hs2 : s ^ 2 = 1 - h ^ 2) (x : Fin 24 → ℝ) :
    lift073 (KWDensity055.A055 h s x)
      = KWAngularOperator.formAct (KWAngularOperator.K 0) ((-h * s) • lift073 x)
        + KWAngularOperator.formAct (KWAngularOperator.K 2) ((s ^ 2) • lift073 x) := by
  rw [hs2, ← lift073_smul (-h * s) x, ← lift073_smul (1 - h ^ 2) x, lift073_eq_iff]
  intro j
  fin_cases j
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 3 + (((1 : ℝ) + -(h ^ 2))) * x 9 = (0 * (-h * s * x 0) + 1 * (-h * s * x 3) + 0 * (-h * s * x 6) + 0 * (-h * s * x 9) + 0 * (-h * s * x 12) + 0 * (-h * s * x 15) + 0 * (-h * s * x 18) + 0 * (-h * s * x 21)) + (0 * ((1 - h ^ 2) * x 0) + 0 * ((1 - h ^ 2) * x 3) + 0 * ((1 - h ^ 2) * x 6) + 1 * ((1 - h ^ 2) * x 9) + 0 * ((1 - h ^ 2) * x 12) + 0 * ((1 - h ^ 2) * x 15) + 0 * ((1 - h ^ 2) * x 18) + 0 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 4 + (((1 : ℝ) + -(h ^ 2))) * x 10 = (0 * (-h * s * x 1) + 1 * (-h * s * x 4) + 0 * (-h * s * x 7) + 0 * (-h * s * x 10) + 0 * (-h * s * x 13) + 0 * (-h * s * x 16) + 0 * (-h * s * x 19) + 0 * (-h * s * x 22)) + (0 * ((1 - h ^ 2) * x 1) + 0 * ((1 - h ^ 2) * x 4) + 0 * ((1 - h ^ 2) * x 7) + 1 * ((1 - h ^ 2) * x 10) + 0 * ((1 - h ^ 2) * x 13) + 0 * ((1 - h ^ 2) * x 16) + 0 * ((1 - h ^ 2) * x 19) + 0 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 5 + (((1 : ℝ) + -(h ^ 2))) * x 11 = (0 * (-h * s * x 2) + 1 * (-h * s * x 5) + 0 * (-h * s * x 8) + 0 * (-h * s * x 11) + 0 * (-h * s * x 14) + 0 * (-h * s * x 17) + 0 * (-h * s * x 20) + 0 * (-h * s * x 23)) + (0 * ((1 - h ^ 2) * x 2) + 0 * ((1 - h ^ 2) * x 5) + 0 * ((1 - h ^ 2) * x 8) + 1 * ((1 - h ^ 2) * x 11) + 0 * ((1 - h ^ 2) * x 14) + 0 * ((1 - h ^ 2) * x 17) + 0 * ((1 - h ^ 2) * x 20) + 0 * ((1 - h ^ 2) * x 23))
    ring
  · simp only [addApply073, rowExpand073]
    show (h * s) * x 0 + (((-1 : ℝ) + h ^ 2)) * x 18 = ((-1) * (-h * s * x 0) + 0 * (-h * s * x 3) + 0 * (-h * s * x 6) + 0 * (-h * s * x 9) + 0 * (-h * s * x 12) + 0 * (-h * s * x 15) + 0 * (-h * s * x 18) + 0 * (-h * s * x 21)) + (0 * ((1 - h ^ 2) * x 0) + 0 * ((1 - h ^ 2) * x 3) + 0 * ((1 - h ^ 2) * x 6) + 0 * ((1 - h ^ 2) * x 9) + 0 * ((1 - h ^ 2) * x 12) + 0 * ((1 - h ^ 2) * x 15) + (-1) * ((1 - h ^ 2) * x 18) + 0 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (h * s) * x 1 + (((-1 : ℝ) + h ^ 2)) * x 19 = ((-1) * (-h * s * x 1) + 0 * (-h * s * x 4) + 0 * (-h * s * x 7) + 0 * (-h * s * x 10) + 0 * (-h * s * x 13) + 0 * (-h * s * x 16) + 0 * (-h * s * x 19) + 0 * (-h * s * x 22)) + (0 * ((1 - h ^ 2) * x 1) + 0 * ((1 - h ^ 2) * x 4) + 0 * ((1 - h ^ 2) * x 7) + 0 * ((1 - h ^ 2) * x 10) + 0 * ((1 - h ^ 2) * x 13) + 0 * ((1 - h ^ 2) * x 16) + (-1) * ((1 - h ^ 2) * x 19) + 0 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (h * s) * x 2 + (((-1 : ℝ) + h ^ 2)) * x 20 = ((-1) * (-h * s * x 2) + 0 * (-h * s * x 5) + 0 * (-h * s * x 8) + 0 * (-h * s * x 11) + 0 * (-h * s * x 14) + 0 * (-h * s * x 17) + 0 * (-h * s * x 20) + 0 * (-h * s * x 23)) + (0 * ((1 - h ^ 2) * x 2) + 0 * ((1 - h ^ 2) * x 5) + 0 * ((1 - h ^ 2) * x 8) + 0 * ((1 - h ^ 2) * x 11) + 0 * ((1 - h ^ 2) * x 14) + 0 * ((1 - h ^ 2) * x 17) + (-1) * ((1 - h ^ 2) * x 20) + 0 * ((1 - h ^ 2) * x 23))
    ring
  · simp only [addApply073, rowExpand073]
    show (((1 : ℝ) + -(h ^ 2))) * x 15 + (h * s) * x 21 = (0 * (-h * s * x 0) + 0 * (-h * s * x 3) + 0 * (-h * s * x 6) + 0 * (-h * s * x 9) + 0 * (-h * s * x 12) + 0 * (-h * s * x 15) + 0 * (-h * s * x 18) + (-1) * (-h * s * x 21)) + (0 * ((1 - h ^ 2) * x 0) + 0 * ((1 - h ^ 2) * x 3) + 0 * ((1 - h ^ 2) * x 6) + 0 * ((1 - h ^ 2) * x 9) + 0 * ((1 - h ^ 2) * x 12) + 1 * ((1 - h ^ 2) * x 15) + 0 * ((1 - h ^ 2) * x 18) + 0 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (((1 : ℝ) + -(h ^ 2))) * x 16 + (h * s) * x 22 = (0 * (-h * s * x 1) + 0 * (-h * s * x 4) + 0 * (-h * s * x 7) + 0 * (-h * s * x 10) + 0 * (-h * s * x 13) + 0 * (-h * s * x 16) + 0 * (-h * s * x 19) + (-1) * (-h * s * x 22)) + (0 * ((1 - h ^ 2) * x 1) + 0 * ((1 - h ^ 2) * x 4) + 0 * ((1 - h ^ 2) * x 7) + 0 * ((1 - h ^ 2) * x 10) + 0 * ((1 - h ^ 2) * x 13) + 1 * ((1 - h ^ 2) * x 16) + 0 * ((1 - h ^ 2) * x 19) + 0 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (((1 : ℝ) + -(h ^ 2))) * x 17 + (h * s) * x 23 = (0 * (-h * s * x 2) + 0 * (-h * s * x 5) + 0 * (-h * s * x 8) + 0 * (-h * s * x 11) + 0 * (-h * s * x 14) + 0 * (-h * s * x 17) + 0 * (-h * s * x 20) + (-1) * (-h * s * x 23)) + (0 * ((1 - h ^ 2) * x 2) + 0 * ((1 - h ^ 2) * x 5) + 0 * ((1 - h ^ 2) * x 8) + 0 * ((1 - h ^ 2) * x 11) + 0 * ((1 - h ^ 2) * x 14) + 1 * ((1 - h ^ 2) * x 17) + 0 * ((1 - h ^ 2) * x 20) + 0 * ((1 - h ^ 2) * x 23))
    ring
  · simp only [addApply073, rowExpand073]
    show (((-1 : ℝ) + h ^ 2)) * x 0 + (-(h * s)) * x 18 = (0 * (-h * s * x 0) + 0 * (-h * s * x 3) + 0 * (-h * s * x 6) + 0 * (-h * s * x 9) + 0 * (-h * s * x 12) + 0 * (-h * s * x 15) + 1 * (-h * s * x 18) + 0 * (-h * s * x 21)) + ((-1) * ((1 - h ^ 2) * x 0) + 0 * ((1 - h ^ 2) * x 3) + 0 * ((1 - h ^ 2) * x 6) + 0 * ((1 - h ^ 2) * x 9) + 0 * ((1 - h ^ 2) * x 12) + 0 * ((1 - h ^ 2) * x 15) + 0 * ((1 - h ^ 2) * x 18) + 0 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (((-1 : ℝ) + h ^ 2)) * x 1 + (-(h * s)) * x 19 = (0 * (-h * s * x 1) + 0 * (-h * s * x 4) + 0 * (-h * s * x 7) + 0 * (-h * s * x 10) + 0 * (-h * s * x 13) + 0 * (-h * s * x 16) + 1 * (-h * s * x 19) + 0 * (-h * s * x 22)) + ((-1) * ((1 - h ^ 2) * x 1) + 0 * ((1 - h ^ 2) * x 4) + 0 * ((1 - h ^ 2) * x 7) + 0 * ((1 - h ^ 2) * x 10) + 0 * ((1 - h ^ 2) * x 13) + 0 * ((1 - h ^ 2) * x 16) + 0 * ((1 - h ^ 2) * x 19) + 0 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (((-1 : ℝ) + h ^ 2)) * x 2 + (-(h * s)) * x 20 = (0 * (-h * s * x 2) + 0 * (-h * s * x 5) + 0 * (-h * s * x 8) + 0 * (-h * s * x 11) + 0 * (-h * s * x 14) + 0 * (-h * s * x 17) + 1 * (-h * s * x 20) + 0 * (-h * s * x 23)) + ((-1) * ((1 - h ^ 2) * x 2) + 0 * ((1 - h ^ 2) * x 5) + 0 * ((1 - h ^ 2) * x 8) + 0 * ((1 - h ^ 2) * x 11) + 0 * ((1 - h ^ 2) * x 14) + 0 * ((1 - h ^ 2) * x 17) + 0 * ((1 - h ^ 2) * x 20) + 0 * ((1 - h ^ 2) * x 23))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 15 + (((1 : ℝ) + -(h ^ 2))) * x 21 = (0 * (-h * s * x 0) + 0 * (-h * s * x 3) + 0 * (-h * s * x 6) + 0 * (-h * s * x 9) + 0 * (-h * s * x 12) + 1 * (-h * s * x 15) + 0 * (-h * s * x 18) + 0 * (-h * s * x 21)) + (0 * ((1 - h ^ 2) * x 0) + 0 * ((1 - h ^ 2) * x 3) + 0 * ((1 - h ^ 2) * x 6) + 0 * ((1 - h ^ 2) * x 9) + 0 * ((1 - h ^ 2) * x 12) + 0 * ((1 - h ^ 2) * x 15) + 0 * ((1 - h ^ 2) * x 18) + 1 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 16 + (((1 : ℝ) + -(h ^ 2))) * x 22 = (0 * (-h * s * x 1) + 0 * (-h * s * x 4) + 0 * (-h * s * x 7) + 0 * (-h * s * x 10) + 0 * (-h * s * x 13) + 1 * (-h * s * x 16) + 0 * (-h * s * x 19) + 0 * (-h * s * x 22)) + (0 * ((1 - h ^ 2) * x 1) + 0 * ((1 - h ^ 2) * x 4) + 0 * ((1 - h ^ 2) * x 7) + 0 * ((1 - h ^ 2) * x 10) + 0 * ((1 - h ^ 2) * x 13) + 0 * ((1 - h ^ 2) * x 16) + 0 * ((1 - h ^ 2) * x 19) + 1 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 17 + (((1 : ℝ) + -(h ^ 2))) * x 23 = (0 * (-h * s * x 2) + 0 * (-h * s * x 5) + 0 * (-h * s * x 8) + 0 * (-h * s * x 11) + 0 * (-h * s * x 14) + 1 * (-h * s * x 17) + 0 * (-h * s * x 20) + 0 * (-h * s * x 23)) + (0 * ((1 - h ^ 2) * x 2) + 0 * ((1 - h ^ 2) * x 5) + 0 * ((1 - h ^ 2) * x 8) + 0 * ((1 - h ^ 2) * x 11) + 0 * ((1 - h ^ 2) * x 14) + 0 * ((1 - h ^ 2) * x 17) + 0 * ((1 - h ^ 2) * x 20) + 1 * ((1 - h ^ 2) * x 23))
    ring
  · simp only [addApply073, rowExpand073]
    show (((-1 : ℝ) + h ^ 2)) * x 6 + (h * s) * x 12 = (0 * (-h * s * x 0) + 0 * (-h * s * x 3) + 0 * (-h * s * x 6) + 0 * (-h * s * x 9) + (-1) * (-h * s * x 12) + 0 * (-h * s * x 15) + 0 * (-h * s * x 18) + 0 * (-h * s * x 21)) + (0 * ((1 - h ^ 2) * x 0) + 0 * ((1 - h ^ 2) * x 3) + (-1) * ((1 - h ^ 2) * x 6) + 0 * ((1 - h ^ 2) * x 9) + 0 * ((1 - h ^ 2) * x 12) + 0 * ((1 - h ^ 2) * x 15) + 0 * ((1 - h ^ 2) * x 18) + 0 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (((-1 : ℝ) + h ^ 2)) * x 7 + (h * s) * x 13 = (0 * (-h * s * x 1) + 0 * (-h * s * x 4) + 0 * (-h * s * x 7) + 0 * (-h * s * x 10) + (-1) * (-h * s * x 13) + 0 * (-h * s * x 16) + 0 * (-h * s * x 19) + 0 * (-h * s * x 22)) + (0 * ((1 - h ^ 2) * x 1) + 0 * ((1 - h ^ 2) * x 4) + (-1) * ((1 - h ^ 2) * x 7) + 0 * ((1 - h ^ 2) * x 10) + 0 * ((1 - h ^ 2) * x 13) + 0 * ((1 - h ^ 2) * x 16) + 0 * ((1 - h ^ 2) * x 19) + 0 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (((-1 : ℝ) + h ^ 2)) * x 8 + (h * s) * x 14 = (0 * (-h * s * x 2) + 0 * (-h * s * x 5) + 0 * (-h * s * x 8) + 0 * (-h * s * x 11) + (-1) * (-h * s * x 14) + 0 * (-h * s * x 17) + 0 * (-h * s * x 20) + 0 * (-h * s * x 23)) + (0 * ((1 - h ^ 2) * x 2) + 0 * ((1 - h ^ 2) * x 5) + (-1) * ((1 - h ^ 2) * x 8) + 0 * ((1 - h ^ 2) * x 11) + 0 * ((1 - h ^ 2) * x 14) + 0 * ((1 - h ^ 2) * x 17) + 0 * ((1 - h ^ 2) * x 20) + 0 * ((1 - h ^ 2) * x 23))
    ring
  · simp only [addApply073, rowExpand073]
    show (((1 : ℝ) + -(h ^ 2))) * x 3 + (h * s) * x 9 = (0 * (-h * s * x 0) + 0 * (-h * s * x 3) + 0 * (-h * s * x 6) + (-1) * (-h * s * x 9) + 0 * (-h * s * x 12) + 0 * (-h * s * x 15) + 0 * (-h * s * x 18) + 0 * (-h * s * x 21)) + (0 * ((1 - h ^ 2) * x 0) + 1 * ((1 - h ^ 2) * x 3) + 0 * ((1 - h ^ 2) * x 6) + 0 * ((1 - h ^ 2) * x 9) + 0 * ((1 - h ^ 2) * x 12) + 0 * ((1 - h ^ 2) * x 15) + 0 * ((1 - h ^ 2) * x 18) + 0 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (((1 : ℝ) + -(h ^ 2))) * x 4 + (h * s) * x 10 = (0 * (-h * s * x 1) + 0 * (-h * s * x 4) + 0 * (-h * s * x 7) + (-1) * (-h * s * x 10) + 0 * (-h * s * x 13) + 0 * (-h * s * x 16) + 0 * (-h * s * x 19) + 0 * (-h * s * x 22)) + (0 * ((1 - h ^ 2) * x 1) + 1 * ((1 - h ^ 2) * x 4) + 0 * ((1 - h ^ 2) * x 7) + 0 * ((1 - h ^ 2) * x 10) + 0 * ((1 - h ^ 2) * x 13) + 0 * ((1 - h ^ 2) * x 16) + 0 * ((1 - h ^ 2) * x 19) + 0 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (((1 : ℝ) + -(h ^ 2))) * x 5 + (h * s) * x 11 = (0 * (-h * s * x 2) + 0 * (-h * s * x 5) + 0 * (-h * s * x 8) + (-1) * (-h * s * x 11) + 0 * (-h * s * x 14) + 0 * (-h * s * x 17) + 0 * (-h * s * x 20) + 0 * (-h * s * x 23)) + (0 * ((1 - h ^ 2) * x 2) + 1 * ((1 - h ^ 2) * x 5) + 0 * ((1 - h ^ 2) * x 8) + 0 * ((1 - h ^ 2) * x 11) + 0 * ((1 - h ^ 2) * x 14) + 0 * ((1 - h ^ 2) * x 17) + 0 * ((1 - h ^ 2) * x 20) + 0 * ((1 - h ^ 2) * x 23))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 6 + (((-1 : ℝ) + h ^ 2)) * x 12 = (0 * (-h * s * x 0) + 0 * (-h * s * x 3) + 1 * (-h * s * x 6) + 0 * (-h * s * x 9) + 0 * (-h * s * x 12) + 0 * (-h * s * x 15) + 0 * (-h * s * x 18) + 0 * (-h * s * x 21)) + (0 * ((1 - h ^ 2) * x 0) + 0 * ((1 - h ^ 2) * x 3) + 0 * ((1 - h ^ 2) * x 6) + 0 * ((1 - h ^ 2) * x 9) + (-1) * ((1 - h ^ 2) * x 12) + 0 * ((1 - h ^ 2) * x 15) + 0 * ((1 - h ^ 2) * x 18) + 0 * ((1 - h ^ 2) * x 21))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 7 + (((-1 : ℝ) + h ^ 2)) * x 13 = (0 * (-h * s * x 1) + 0 * (-h * s * x 4) + 1 * (-h * s * x 7) + 0 * (-h * s * x 10) + 0 * (-h * s * x 13) + 0 * (-h * s * x 16) + 0 * (-h * s * x 19) + 0 * (-h * s * x 22)) + (0 * ((1 - h ^ 2) * x 1) + 0 * ((1 - h ^ 2) * x 4) + 0 * ((1 - h ^ 2) * x 7) + 0 * ((1 - h ^ 2) * x 10) + (-1) * ((1 - h ^ 2) * x 13) + 0 * ((1 - h ^ 2) * x 16) + 0 * ((1 - h ^ 2) * x 19) + 0 * ((1 - h ^ 2) * x 22))
    ring
  · simp only [addApply073, rowExpand073]
    show (-(h * s)) * x 8 + (((-1 : ℝ) + h ^ 2)) * x 14 = (0 * (-h * s * x 2) + 0 * (-h * s * x 5) + 1 * (-h * s * x 8) + 0 * (-h * s * x 11) + 0 * (-h * s * x 14) + 0 * (-h * s * x 17) + 0 * (-h * s * x 20) + 0 * (-h * s * x 23)) + (0 * ((1 - h ^ 2) * x 2) + 0 * ((1 - h ^ 2) * x 5) + 0 * ((1 - h ^ 2) * x 8) + 0 * ((1 - h ^ 2) * x 11) + (-1) * ((1 - h ^ 2) * x 14) + 0 * ((1 - h ^ 2) * x 17) + 0 * ((1 - h ^ 2) * x 20) + 0 * ((1 - h ^ 2) * x 23))
    ring

/-! ### Target 3: the Gamma map is the actual meridian `gammaFiber` -/

theorem Gamma055_physical073 (h s : ℝ) (hh : 0 < h) (hs : 0 < s)
    (hs2 : s ^ 2 = 1 - h ^ 2) (x : Fin 24 → ℝ) :
    lift073 (KWDensity055.Gamma055 h s x)
      = KWAngularOperator.gammaFiber (n073 h s) (lift073 x) := by
  rw [lift073_eq_iff]
  intro j
  fin_cases j
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 3 + (h) * x 9 = s * (0 * x 0 + 1 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + 0 * (0 * x 0 + 0 * x 3 + 1 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + h * (0 * x 0 + 0 * x 3 + 0 * x 6 + 1 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 4 + (h) * x 10 = s * (0 * x 1 + 1 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + 0 * (0 * x 1 + 0 * x 4 + 1 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + h * (0 * x 1 + 0 * x 4 + 0 * x 7 + 1 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 5 + (h) * x 11 = s * (0 * x 2 + 1 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + 0 * (0 * x 2 + 0 * x 5 + 1 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + h * (0 * x 2 + 0 * x 5 + 0 * x 8 + 1 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(s)) * x 0 + (-(h)) * x 18 = s * ((-1) * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + 0 * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 1 * x 21) + h * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + (-1) * x 18 + 0 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(s)) * x 1 + (-(h)) * x 19 = s * ((-1) * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + 0 * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 1 * x 22) + h * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + (-1) * x 19 + 0 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(s)) * x 2 + (-(h)) * x 20 = s * ((-1) * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + 0 * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 1 * x 23) + h * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + (-1) * x 20 + 0 * x 23)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (h) * x 15 + (-(s)) * x 21 = s * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + (-1) * x 21) + 0 * ((-1) * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + h * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 1 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (h) * x 16 + (-(s)) * x 22 = s * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + (-1) * x 22) + 0 * ((-1) * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + h * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 1 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (h) * x 17 + (-(s)) * x 23 = s * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + (-1) * x 23) + 0 * ((-1) * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + h * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 1 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(h)) * x 0 + (s) * x 18 = s * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 1 * x 18 + 0 * x 21) + 0 * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + (-1) * x 15 + 0 * x 18 + 0 * x 21) + h * ((-1) * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(h)) * x 1 + (s) * x 19 = s * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 1 * x 19 + 0 * x 22) + 0 * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + (-1) * x 16 + 0 * x 19 + 0 * x 22) + h * ((-1) * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(h)) * x 2 + (s) * x 20 = s * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 1 * x 20 + 0 * x 23) + 0 * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + (-1) * x 17 + 0 * x 20 + 0 * x 23) + h * ((-1) * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 15 + (h) * x 21 = s * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 1 * x 15 + 0 * x 18 + 0 * x 21) + 0 * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 1 * x 18 + 0 * x 21) + h * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 1 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 16 + (h) * x 22 = s * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 1 * x 16 + 0 * x 19 + 0 * x 22) + 0 * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 1 * x 19 + 0 * x 22) + h * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 1 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 17 + (h) * x 23 = s * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 1 * x 17 + 0 * x 20 + 0 * x 23) + 0 * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 1 * x 20 + 0 * x 23) + h * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 1 * x 23)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(h)) * x 6 + (-(s)) * x 12 = s * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + (-1) * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + 0 * (0 * x 0 + 0 * x 3 + 0 * x 6 + 1 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + h * (0 * x 0 + 0 * x 3 + (-1) * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(h)) * x 7 + (-(s)) * x 13 = s * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + (-1) * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + 0 * (0 * x 1 + 0 * x 4 + 0 * x 7 + 1 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + h * (0 * x 1 + 0 * x 4 + (-1) * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (-(h)) * x 8 + (-(s)) * x 14 = s * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + (-1) * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + 0 * (0 * x 2 + 0 * x 5 + 0 * x 8 + 1 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + h * (0 * x 2 + 0 * x 5 + (-1) * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (h) * x 3 + (-(s)) * x 9 = s * (0 * x 0 + 0 * x 3 + 0 * x 6 + (-1) * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + 0 * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + (-1) * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + h * (0 * x 0 + 1 * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (h) * x 4 + (-(s)) * x 10 = s * (0 * x 1 + 0 * x 4 + 0 * x 7 + (-1) * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + 0 * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + (-1) * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + h * (0 * x 1 + 1 * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (h) * x 5 + (-(s)) * x 11 = s * (0 * x 2 + 0 * x 5 + 0 * x 8 + (-1) * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + 0 * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + (-1) * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + h * (0 * x 2 + 1 * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 6 + (-(h)) * x 12 = s * (0 * x 0 + 0 * x 3 + 1 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + 0 * (0 * x 0 + (-1) * x 3 + 0 * x 6 + 0 * x 9 + 0 * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21) + h * (0 * x 0 + 0 * x 3 + 0 * x 6 + 0 * x 9 + (-1) * x 12 + 0 * x 15 + 0 * x 18 + 0 * x 21)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 7 + (-(h)) * x 13 = s * (0 * x 1 + 0 * x 4 + 1 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + 0 * (0 * x 1 + (-1) * x 4 + 0 * x 7 + 0 * x 10 + 0 * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22) + h * (0 * x 1 + 0 * x 4 + 0 * x 7 + 0 * x 10 + (-1) * x 13 + 0 * x 16 + 0 * x 19 + 0 * x 22)
    ring
  · simp only [gammaRow073, rowExpand073, n073_zero, n073_one, n073_two]
    show (s) * x 8 + (-(h)) * x 14 = s * (0 * x 2 + 0 * x 5 + 1 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + 0 * (0 * x 2 + (-1) * x 5 + 0 * x 8 + 0 * x 11 + 0 * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23) + h * (0 * x 2 + 0 * x 5 + 0 * x 8 + 0 * x 11 + (-1) * x 14 + 0 * x 17 + 0 * x 20 + 0 * x 23)
    ring

end KWLaneB073

#print axioms KWLaneB073.Cphi055_physical073
#print axioms KWLaneB073.A055_physical073
#print axioms KWLaneB073.Gamma055_physical073
