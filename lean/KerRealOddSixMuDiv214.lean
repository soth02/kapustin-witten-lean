import KerRealOddSixRawRows205
import KerRealEvenSixPolynomialAdapter1226
import KerRealEvenSixDefectSmoothness1227

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixMuDiv214
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open scoped ContDiff Topology

/-- The upper half-space `spatialH = {z | 0 < z 2}` is open. -/
theorem spatialH_isOpen214 : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

/-- The literal line derivative `spatialCoordDeriv` of a function differentiable at `z`
is a genuine derivative along the coordinate line through `z`. -/
theorem line_hasDerivAt214 (φ : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hφ : DifferentiableAt ℝ φ z) :
    HasDerivAt (fun s => φ (Function.update z j s)) (spatialCoordDeriv φ z j) (z j) := by
  have h1 : DifferentiableAt ℝ (fun s : ℝ => Function.update z j s) (z j) :=
    (hasDerivAt_update z j (z j)).differentiableAt
  have h2 : DifferentiableAt ℝ φ (Function.update z j (z j)) := by
    rw [Function.update_eq_self]; exact hφ
  exact (h2.comp (z j) h1).hasDerivAt

/-- Each literal sector-4 coordinate `co 4 k f` is differentiable at a point of `spatialH`. -/
theorem co_differentiableAt214 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (z : SpatialPoint) (hz : z ∈ spatialH)
    (k : ℕ) : DifferentiableAt ℝ (co 4 k f) z := by
  have hfz : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (spatialH_isOpen214.mem_nhds hz)).differentiableAt
      (by simp)
  exact DifferentiableAt.inner ℝ hfz (differentiableAt_const _)

theorem mu_div214 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hP : (polyP d z)^2 + (polyQ z)^2 ≠ 0)
    (hker : Hpt d (decode (proj 4 f)) z = 0) :
    pairDerivative (muQuotient d (oddB f)) 0 z 0 +
        pairDerivative (muQuotient d (oddB f)) 1 z 1 =
      (weight d z)⁻¹ * oddC f z 1 := by
  -- rows e5, e6 of the accepted odd-six residual system, at the kernel point
  have hrows := (KerRealOddSixRawRows205.hpt_eq_zero_iff_residuals_odd6205 d f hf z hz).mp hker
  dsimp only at hrows
  obtain ⟨-, -, -, -, e5, e6, -, -⟩ := hrows
  obtain ⟨hp, hq⟩ := KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z
  rw [hp, hq] at e5 e6
  have e21 : (2 : ℕ) - 1 = 1 := rfl
  -- line derivatives of the two numerator coordinates B = co 4 0 f, D = co 4 1 f
  have hB := co_differentiableAt214 f hf z hz 0
  have hD := co_differentiableAt214 f hf z hz 1
  have hB0 := line_hasDerivAt214 (co 4 0 f) z 0 hB
  have hB1 := line_hasDerivAt214 (co 4 0 f) z 1 hB
  have hD0 := line_hasDerivAt214 (co 4 1 f) z 0 hD
  have hD1 := line_hasDerivAt214 (co 4 1 f) z 1 hD
  -- line derivatives of the polynomials P = x^2 - w^2 - a^2, Q = 2 x w
  have hP0 : HasDerivAt (fun s => polyP d (Function.update z 0 s)) (2 * z 0) (z 0) := by
    have e : (fun s => polyP d (Function.update z 0 s)) = fun s => s^2 - (z 1)^2 - d.a^2 := by
      funext s; simp [polyP, Function.update_apply]
    rw [e]
    have h := ((hasDerivAt_pow 2 (z 0)).sub_const ((z 1)^2)).sub_const (d.a^2)
    simp only [e21, pow_one, Nat.cast_ofNat] at h
    exact h
  have hP1 : HasDerivAt (fun s => polyP d (Function.update z 1 s)) (-(2 * z 1)) (z 1) := by
    have e : (fun s => polyP d (Function.update z 1 s)) = fun s => (z 0)^2 - s^2 - d.a^2 := by
      funext s; simp [polyP, Function.update_apply]
    rw [e]
    have h := ((hasDerivAt_pow 2 (z 1)).const_sub ((z 0)^2)).sub_const (d.a^2)
    simp only [e21, pow_one, Nat.cast_ofNat] at h
    exact h
  have hQ0 : HasDerivAt (fun s => polyQ (Function.update z 0 s)) (2 * z 1) (z 0) := by
    have e : (fun s => polyQ (Function.update z 0 s)) = fun s => 2 * s * z 1 := by
      funext s; simp [polyQ, Function.update_apply]
    rw [e]
    have h := ((hasDerivAt_id' (z 0)).const_mul 2).mul_const (z 1)
    simp only [mul_one] at h
    exact h
  have hQ1 : HasDerivAt (fun s => polyQ (Function.update z 1 s)) (2 * z 0) (z 1) := by
    have e : (fun s => polyQ (Function.update z 1 s)) = fun s => 2 * z 0 * s := by
      funext s; simp [polyQ, Function.update_apply]
    rw [e]
    have h := (hasDerivAt_id' (z 1)).const_mul (2 * z 0)
    simp only [mul_one] at h
    exact h
  have hden : Real.sqrt 2 * ((polyP d z)^2 + (polyQ z)^2) ≠ 0 :=
    mul_ne_zero (by positivity) hP
  -- quotient rule for the two components of muQuotient along the x and w lines
  have hq0 := ((hP0.mul hB0).sub (hQ0.mul hD0)).div
    (((hP0.pow 2).add (hQ0.pow 2)).const_mul (Real.sqrt 2))
    (by simp only [Function.update_eq_self]; exact hden)
  have hq1 := ((hP1.mul hD1).add (hQ1.mul hB1)).div
    (((hP1.pow 2).add (hQ1.pow 2)).const_mul (Real.sqrt 2))
    (by simp only [Function.update_eq_self]; exact hden)
  simp only [Function.update_eq_self, e21, pow_one, Nat.cast_ofNat] at hq0 hq1
  have hm0 : HasDerivAt (fun s => muQuotient d (oddB f) (Function.update z 0 s) 0) _ (z 0) := hq0
  have hm1 : HasDerivAt (fun s => muQuotient d (oddB f) (Function.update z 1 s) 1) _ (z 1) := hq1
  change deriv (fun s => muQuotient d (oddB f) (Function.update z 0 s) 0) (z 0) +
      deriv (fun s => muQuotient d (oddB f) (Function.update z 1 s) 1) (z 1) =
    (weight d z)⁻¹ * co 4 3 f z
  rw [hm0.deriv, hm1.deriv, div_add_div_same, div_eq_iff (pow_ne_zero 2 hden)]
  linear_combination (Real.sqrt 2 * ((polyP d z)^2 + (polyQ z)^2)) *
    (polyP d z * e6 - polyQ z * e5)

end KerRealOddSixMuDiv214
