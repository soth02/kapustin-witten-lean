import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWStaticKWAlgebra KWA3TransverseSymmetry Input2ChargeOnePotentialClifford269

namespace Input2LiteralAlpha400

set_option maxHeartbeats 800000 in
theorem literal_alpha_closed
    (α : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hα : ∀ w : Fin 8 → Vec, α w = realRows 2 (reconstructedPotential ![0, 0, 1] 1 1 0 w))
    (w : Fin 8 → Vec) :
    α w = ![![w 1 1 + w 2 2, -w 1 0 + w 7 2, -w 2 0 - w 7 1],
      ![-w 0 1 - w 7 2, w 0 0 + w 2 2, -w 2 1 + w 7 0],
      ![-w 0 2 + w 7 1, -w 1 2 - w 7 0, w 0 0 + w 1 1],
      ![-w 5 2 + w 6 1, w 4 2 - w 6 0, -w 4 1 + w 5 0],
      ![-w 5 1 - w 6 2, -w 3 2 + w 5 0, w 3 1 + w 6 0],
      ![w 3 2 + w 4 1, -w 4 0 - w 6 2, -w 3 0 + w 6 1],
      ![-w 3 1 + w 4 2, w 3 0 + w 5 2, -w 4 0 - w 5 1],
      ![w 1 2 - w 2 1, -w 0 2 + w 2 0, w 0 1 - w 1 0]] := by
  rw [hα, realRows_two]
  simp only [pot_closed_row0, pot_closed_row1, pot_closed_row2, pot_closed_row3,
    pot_closed_row4, pot_closed_row5, pot_closed_row6, pot_closed_row7]
  funext r k
  fin_cases r <;> fin_cases k <;> simp <;> ring

/-- Helper: explicit closed form of `α (α w)`, derived from `literal_alpha_closed`. -/
theorem literal_alpha_sq
    (α : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hα : ∀ w : Fin 8 → Vec, α w = realRows 2 (reconstructedPotential ![0, 0, 1] 1 1 0 w))
    (w : Fin 8 → Vec) :
    α (α w) =
  ![![2 * w 0 0 + w 1 1 + w 2 2, 2 * w 0 1 - w 1 0 + w 7 2, 2 * w 0 2 - w 2 0 - w 7 1],
      ![-w 0 1 + 2 * w 1 0 - w 7 2, w 0 0 + 2 * w 1 1 + w 2 2, 2 * w 1 2 - w 2 1 + w 7 0],
      ![-w 0 2 + 2 * w 2 0 + w 7 1, -w 1 2 + 2 * w 2 1 - w 7 0, w 0 0 + w 1 1 + 2 * w 2 2],
      ![2 * w 3 0 + w 5 2 - w 6 1, 2 * w 3 1 - w 4 2 + w 6 0, 2 * w 3 2 + w 4 1 - w 5 0],
      ![2 * w 4 0 + w 5 1 + w 6 2, w 3 2 + 2 * w 4 1 - w 5 0, -w 3 1 + 2 * w 4 2 - w 6 0],
      ![-w 3 2 - w 4 1 + 2 * w 5 0, w 4 0 + 2 * w 5 1 + w 6 2, w 3 0 + 2 * w 5 2 - w 6 1],
      ![w 3 1 - w 4 2 + 2 * w 6 0, -w 3 0 - w 5 2 + 2 * w 6 1, w 4 0 + w 5 1 + 2 * w 6 2],
      ![w 1 2 - w 2 1 + 2 * w 7 0, -w 0 2 + w 2 0 + 2 * w 7 1, w 0 1 - w 1 0 + 2 * w 7 2]] := by
  have hc := literal_alpha_closed α hα
  rw [hc (α w)]
  funext r k
  fin_cases r <;> fin_cases k <;> simp <;> rw [hc w] <;> simp <;> ring

set_option maxHeartbeats 800000 in
theorem literal_alpha_quartic
    (α : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hα : ∀ w : Fin 8 → Vec, α w = realRows 2 (reconstructedPotential ![0, 0, 1] 1 1 0 w))
    (w : Fin 8 → Vec) :
    α (α (α (α w))) - (5 : ℝ) • α (α w) + (4 : ℝ) • w = 0 := by
  have hs := literal_alpha_sq α hα
  rw [hs (α (α w))]
  funext r k
  fin_cases r <;> fin_cases k <;> simp <;> rw [hs w] <;> simp <;> ring

end Input2LiteralAlpha400
