import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# J10 seam (a) unit SA9: Whitney radius and measure algebra (1190)

Proves the accepted contract unit `KerRealSeamAPort1186.SA9_stmt`
(work/parallel-kw/kerreal-seamaport-1186-0c3dee/src/KerRealSeamAPortContract1186.lean:180-182,
sha256 ac188a95…4fce), whose body is

  ∀ s I H : ℝ, 0 < s → 0 ≤ H → I ≤ (5 * s / 4) ^ 2 * H ^ 2 →
    Real.sqrt (((s / 4) ^ 3)⁻¹ * I) ≤ 10 * H / Real.sqrt s

Port source: accepted Written 1172 (kerreal-j10fibre-1172-03076c PROOF.md), the 999 `scale_algebra999`
step with `s^(-1/2) = 1/√s`. Route (rpow-free):
  ((s/4)^3)⁻¹ · (5s/4)^2 · H^2 = 100 H^2 / s = (10 H / √s)^2,
then monotonicity of the inverse-volume factor and of `Real.sqrt`, and `√(x^2) = x` for `x ≥ 0`.

This module imports Mathlib only; it does NOT import the 1186 contract module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KerRealSeamARadiusAlgebra1190

/-- The rpow-free identity: inverse ball-volume factor times the Hardy-side mass bound is the square of
the seam bound, `((s/4)^3)⁻¹ * ((5s/4)^2 * H^2) = (10 H / √s)^2`, for `s > 0`. -/
theorem seamA_radiusAlgebra_identity1190 (s H : ℝ) (hs : 0 < s) :
    ((s / 4) ^ 3)⁻¹ * ((5 * s / 4) ^ 2 * H ^ 2) = (10 * H / Real.sqrt s) ^ 2 := by
  rw [div_pow (10 * H) (Real.sqrt s) 2, Real.sq_sqrt hs.le]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- SA9 (J10 seam (a)): the Whitney radius / measure algebra inequality, with exactly the binders and
spelling of `KerRealSeamAPort1186.SA9_stmt`. -/
theorem seamA_SA9_radiusAlgebra1190 :
    ∀ s I H : ℝ, 0 < s → 0 ≤ H → I ≤ (5 * s / 4) ^ 2 * H ^ 2 →
      Real.sqrt (((s / 4) ^ 3)⁻¹ * I) ≤ 10 * H / Real.sqrt s := by
  intro s I H hs hH hI
  have hinv : 0 ≤ ((s / 4) ^ 3)⁻¹ := by positivity
  have hsq : ((s / 4) ^ 3)⁻¹ * I ≤ (10 * H / Real.sqrt s) ^ 2 := by
    rw [← seamA_radiusAlgebra_identity1190 s H hs]
    exact mul_le_mul_of_nonneg_left hI hinv
  have hnn : 0 ≤ 10 * H / Real.sqrt s := div_nonneg (by linarith) (Real.sqrt_nonneg s)
  calc Real.sqrt (((s / 4) ^ 3)⁻¹ * I) ≤ Real.sqrt ((10 * H / Real.sqrt s) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = 10 * H / Real.sqrt s := Real.sqrt_sq hnn

end KerRealSeamARadiusAlgebra1190
