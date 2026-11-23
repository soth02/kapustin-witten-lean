import Input1StepBFiniteElim
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepBOperator

noncomputable def plane (a b : ℝ) : Space := !₂[a,b,0]
noncomputable def axis (c : ℝ) : Space := !₂[0,0,c]

/-- The actual axial connection and the planar quarter turn of the two model Higgs fields. -/
theorem connection_axis (q : Space) (i : Fin 3) :
    modelConnection q i = axis (modelConnection q i 2) := by
  ext j
  revert j
  apply all_lie
  · change _ * 0 = 0
    exact mul_zero _
  · change _ * 0 = 0
    exact mul_zero _
  · rfl

theorem higgs_components (q : Space) :
    modelHiggs q 0 = plane (modelHiggs q 0 0) (modelHiggs q 0 1) ∧
    modelHiggs q 1 = plane (-(modelHiggs q 0 1)) (modelHiggs q 0 0) ∧
    modelHiggs q 2 = axis (modelHiggs q 2 2) := by
  let a : ℝ := (q 0 ^ 2 - q 1 ^ 2) / (2 * q 2 * modelQ q)
  let b : ℝ := (2 * q 0 * q 1) / (2 * q 2 * modelQ q)
  constructor
  · ext j
    revert j
    apply all_lie
    · rfl
    · rfl
    · change -a * 0 - b * 0 = 0
      ring
  constructor
  · ext j
    revert j
    apply all_lie
    · change b * 1 - a * 0 = -(-a * 0 - b * 1)
      ring
    · change b * 0 - a * 1 = -a * 1 - b * 0
      ring
    · change b * 0 - a * 0 = 0
      ring
  · ext j
    revert j
    apply all_lie
    · change _ * 0 = 0
      exact mul_zero _
    · change _ * 0 = 0
      exact mul_zero _
    · rfl

theorem plane_ad0 (a b : ℝ) (v : V) (r : Fin 8) :
    diagonalAd (plane a b) v (r,0) =
      -2 * (b * v (r,2) - 0 * v (r,1)) := rfl

theorem plane_ad1 (a b : ℝ) (v : V) (r : Fin 8) :
    diagonalAd (plane a b) v (r,1) =
      -2 * (0 * v (r,0) - a * v (r,2)) := rfl

theorem plane_ad2 (a b : ℝ) (v : V) (r : Fin 8) :
    diagonalAd (plane a b) v (r,2) =
      -2 * (a * v (r,1) - b * v (r,0)) := rfl

theorem axis_ad0 (c : ℝ) (v : V) (r : Fin 8) :
    diagonalAd (axis c) v (r,0) =
      -2 * (0 * v (r,2) - c * v (r,1)) := rfl

theorem axis_ad1 (c : ℝ) (v : V) (r : Fin 8) :
    diagonalAd (axis c) v (r,1) =
      -2 * (c * v (r,0) - 0 * v (r,2)) := rfl

theorem axis_ad2 (c : ℝ) (v : V) (r : Fin 8) :
    diagonalAd (axis c) v (r,2) =
      -2 * (0 * v (r,1) - 0 * v (r,0)) := rfl

end Input1StepBOperator
