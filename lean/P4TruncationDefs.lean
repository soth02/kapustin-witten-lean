import A3EuclideanCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace KWP4Truncation
open scoped ENNReal Topology InnerProductSpace
abbrev E := KWA3EuclideanCoordinates.EuclideanState

/-- Rational p=4 weight, defined through the smooth squared norm. -/
def theta (L : ℝ) (z : E) : ℝ := L^2 * ‖z‖^2 / (L^2 + ‖z‖^2)
def G (L : ℝ) (z : E) : E := theta L z • z
def H (L : ℝ) (z : E) : ℝ := L * ‖z‖^2 / Real.sqrt (L^2 + ‖z‖^2)
def radial (L : ℝ) (z : E) : ℝ := 2 * L^4 / (L^2 + ‖z‖^2)^2
def dTheta (L : ℝ) (z : E) : E →L[ℝ] ℝ := radial L z • innerSL ℝ z
def dG (L : ℝ) (z : E) : E →L[ℝ] E :=
  theta L z • ContinuousLinearMap.id ℝ E + (dTheta L z).smulRight z
def dH (L : ℝ) (z : E) : E →L[ℝ] ℝ :=
  (L * (2 * L^2 + ‖z‖^2) / (Real.sqrt (L^2 + ‖z‖^2))^3) • innerSL ℝ z

theorem denom_pos (L : ℝ) (hL : 0 < L) (z : E) : 0 < L^2 + ‖z‖^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hL) (sq_nonneg _)

theorem theta_nonneg (L : ℝ) (z : E) : 0 ≤ theta L z := by
  unfold theta
  positivity

theorem theta_le_norm_sq (L : ℝ) (hL : 0 < L) (z : E) : theta L z ≤ ‖z‖^2 := by
  rw [theta, div_le_iff₀ (denom_pos L hL z)]
  nlinarith [sq_nonneg (‖z‖^2)]

theorem theta_le_cap (L : ℝ) (hL : 0 < L) (z : E) : theta L z ≤ L^2 := by
  rw [theta, div_le_iff₀ (denom_pos L hL z)]
  nlinarith [sq_nonneg (L^2)]

theorem theta_smooth (L : ℝ) (hL : 0 < L) : ContDiff ℝ ⊤ (theta L) := by
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).div
    (contDiff_const.add (contDiff_norm_sq ℝ)) (fun z => (denom_pos L hL z).ne')

theorem G_smooth (L : ℝ) (hL : 0 < L) : ContDiff ℝ ⊤ (G L) :=
  (theta_smooth L hL).smul contDiff_id

theorem H_smooth (L : ℝ) (hL : 0 < L) : ContDiff ℝ ⊤ (H L) := by
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).div
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun z => (denom_pos L hL z).ne'))
    (fun z => (Real.sqrt_pos.2 (denom_pos L hL z)).ne')

@[simp] theorem G_zero (L : ℝ) : G L 0 = 0 := by simp [G, theta]
@[simp] theorem H_zero (L : ℝ) : H L 0 = 0 := by simp [H]

theorem G_norm (L : ℝ) (z : E) : ‖G L z‖ = theta L z * ‖z‖ := by
  simp [G, norm_smul, Real.norm_of_nonneg (theta_nonneg L z)]

theorem H_sq (L : ℝ) (hL : 0 < L) (z : E) : H L z ^ 2 = ‖z‖^2 * theta L z := by
  have hq := Real.sq_sqrt (denom_pos L hL z).le
  dsimp [H, theta]
  rw [div_pow, hq]
  ring

@[simp] theorem dG_apply (L : ℝ) (z v : E) :
    dG L z v = theta L z • v + (radial L z * ⟪z, v⟫_ℝ) • z := by
  simp [dG, dTheta]

@[simp] theorem dH_apply (L : ℝ) (z v : E) :
    dH L z v = L * (2 * L^2 + ‖z‖^2) / Real.sqrt (L^2 + ‖z‖^2)^3 * ⟪z, v⟫_ℝ := by
  simp [dH]

end KWP4Truncation
