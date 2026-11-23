import P4TruncationBounds

noncomputable section
namespace KWP8Truncation
open scoped Topology InnerProductSpace
abbrev E := KWA3EuclideanCoordinates.EuclideanState

/-- The p=8 weight is a rational polynomial in the squared norm. -/
def theta (L : ℝ) (z : E) : ℝ := L^6 * (‖z‖^2)^3 / (L^6 + (‖z‖^2)^3)
def G (L : ℝ) (z : E) : E := theta L z • z
def H (L : ℝ) (z : E) : ℝ := L^3 * (‖z‖^2)^2 / Real.sqrt (L^6 + (‖z‖^2)^3)
def radial (L : ℝ) (z : E) : ℝ := 6 * L^12 * (‖z‖^2)^2 / (L^6 + (‖z‖^2)^3)^2
def dTheta (L : ℝ) (z : E) : E →L[ℝ] ℝ := radial L z • innerSL ℝ z
def dG (L : ℝ) (z : E) : E →L[ℝ] E :=
  theta L z • ContinuousLinearMap.id ℝ E + (dTheta L z).smulRight z
def dH (L : ℝ) (z : E) : E →L[ℝ] ℝ :=
  (L^3 * ‖z‖^2 * (4 * L^6 + (‖z‖^2)^3) /
    Real.sqrt (L^6 + (‖z‖^2)^3)^3) • innerSL ℝ z

theorem theta_eq (L : ℝ) (z : E) : theta L z = L^6 * ‖z‖^6 / (L^6 + ‖z‖^6) := by
  simp only [theta, ← pow_mul]

theorem H_eq (L : ℝ) (z : E) : H L z = L^3 * ‖z‖^4 / Real.sqrt (L^6 + ‖z‖^6) := by
  simp only [H, ← pow_mul]

theorem denom_pos (L : ℝ) (hL : 0 < L) (z : E) : 0 < L^6 + (‖z‖^2)^3 :=
  add_pos_of_pos_of_nonneg (pow_pos hL _) (by positivity)

theorem theta_nonneg (L : ℝ) (z : E) : 0 ≤ theta L z := by
  unfold theta
  positivity

theorem theta_le_norm_six (L : ℝ) (hL : 0 < L) (z : E) : theta L z ≤ ‖z‖^6 := by
  have hq : 0 < L^6 + ‖z‖^6 := by simpa only [← pow_mul] using denom_pos L hL z
  rw [theta_eq, div_le_iff₀ hq]
  nlinarith [sq_nonneg (‖z‖^6)]

theorem theta_le_cap (L : ℝ) (hL : 0 < L) (z : E) : theta L z ≤ L^6 := by
  rw [theta, div_le_iff₀ (denom_pos L hL z)]
  nlinarith [sq_nonneg (L^6)]

theorem theta_smooth (L : ℝ) (hL : 0 < L) : ContDiff ℝ ⊤ (theta L) := by
  exact (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 3)).div
    (contDiff_const.add ((contDiff_norm_sq ℝ).pow 3)) (fun z => (denom_pos L hL z).ne')

theorem G_smooth (L : ℝ) (hL : 0 < L) : ContDiff ℝ ⊤ (G L) :=
  (theta_smooth L hL).smul contDiff_id

theorem H_smooth (L : ℝ) (hL : 0 < L) : ContDiff ℝ ⊤ (H L) := by
  exact (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2)).div
    ((contDiff_const.add ((contDiff_norm_sq ℝ).pow 3)).sqrt (fun z => (denom_pos L hL z).ne'))
    (fun z => (Real.sqrt_pos.2 (denom_pos L hL z)).ne')

@[simp] theorem G_zero (L : ℝ) : G L 0 = 0 := by simp [G, theta]
@[simp] theorem H_zero (L : ℝ) : H L 0 = 0 := by simp [H]

theorem G_norm (L : ℝ) (z : E) : ‖G L z‖ = theta L z * ‖z‖ := by
  simp [G, norm_smul, Real.norm_of_nonneg (theta_nonneg L z)]

theorem H_nonneg (L : ℝ) (hL : 0 < L) (z : E) : 0 ≤ H L z := by
  unfold H
  positivity

theorem H_sq (L : ℝ) (hL : 0 < L) (z : E) : H L z ^ 2 = ‖z‖^2 * theta L z := by
  have hq := Real.sq_sqrt (denom_pos L hL z).le
  dsimp [H, theta]
  rw [div_pow, hq]
  ring

@[simp] theorem dG_apply (L : ℝ) (z v : E) :
    dG L z v = theta L z • v + (radial L z * ⟪z, v⟫_ℝ) • z := by
  simp [dG, dTheta]

@[simp] theorem dH_apply (L : ℝ) (z v : E) :
    dH L z v = L^3 * ‖z‖^2 * (4 * L^6 + (‖z‖^2)^3) /
      Real.sqrt (L^6 + (‖z‖^2)^3)^3 * ⟪z, v⟫_ℝ := by simp [dH]

end KWP8Truncation
