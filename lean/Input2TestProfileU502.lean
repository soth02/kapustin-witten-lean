import Input2MeridianLiteral451

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff BigOperators

namespace Input2TestProfileU502

theorem test_profile_minus (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (Wcs : ℝ → ℝ → CValue → CValue)
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (b θ : ℝ) (y : Euc3)
    (hy0 : y 0 = Real.sqrt (1 - b ^ 2) * Real.cos θ)
    (hy1 : y 1 = Real.sqrt (1 - b ^ 2) * Real.sin θ) (hy2 : y 2 = b) :
    Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) = ξ b • φ := by
  by_cases hb : ξ b = 0
  · simp [hy2, hb]
  have hd : δ ≤ 1 - b ^ 2 := hδξ b (subset_tsupport ξ (by simpa using hb))
  have hp : 0 < 1 - b ^ 2 := lt_of_lt_of_le hδ hd
  have hr : Real.sqrt (1 - b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hs : y 0 ^ 2 + y 1 ^ 2 = 1 - b ^ 2 := by
    rw [hy0, hy1, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt (le_of_lt hp)]
  have hc : y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.cos θ := by
    rw [hs, hy0, mul_div_cancel_left₀ _ hr]
  have hsn : y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.sin θ := by
    rw [hs, hy1, mul_div_cancel_left₀ _ hr]
  have hw (z : CValue) : W (-θ) (W θ z) = z := by
    have hh := congrArg (fun T : CValue →L[ℂ] CValue => T z) (hWadd (-θ) θ)
    simpa [hW0] using hh.symm
  have he : ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    have h := Complex.exp_mul_I (-(θ : ℂ))
    simpa [Complex.cos_neg, Complex.sin_neg, mul_comm] using h.symm
  have hphase : Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
      ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) ^ k = 1 := by
    rw [he, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 1 <;> congr 1 <;> push_cast <;> ring
  rw [hG y, hc, hsn, ← hW θ φ, hs, hτ1 _ hd, one_mul, hy2]
  rw [ContinuousLinearMap.map_smul_of_tower, map_smul, hw]
  rw [smul_comm (ξ b), ← smul_assoc, smul_eq_mul, hphase, one_smul]


theorem test_profile_plus (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (Wcs : ℝ → ℝ → CValue → CValue)
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (b θ : ℝ) (y : Euc3)
    (hy0 : y 0 = Real.sqrt (1 - b ^ 2) * Real.cos θ)
    (hy1 : y 1 = Real.sqrt (1 - b ^ 2) * Real.sin θ) (hy2 : y 2 = b) :
    Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) = ξ b • φ := by
  by_cases hb : ξ b = 0
  · simp [hy2, hb]
  have hd : δ ≤ 1 - b ^ 2 := hδξ b (subset_tsupport ξ (by simpa using hb))
  have hp : 0 < 1 - b ^ 2 := lt_of_lt_of_le hδ hd
  have hr : Real.sqrt (1 - b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hs : y 0 ^ 2 + y 1 ^ 2 = 1 - b ^ 2 := by
    rw [hy0, hy1, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt (le_of_lt hp)]
  have hc : y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.cos θ := by
    rw [hs, hy0, mul_div_cancel_left₀ _ hr]
  have hsn : y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.sin θ := by
    rw [hs, hy1, mul_div_cancel_left₀ _ hr]
  have hw (z : CValue) : W (-θ) (W θ z) = z := by
    have hh := congrArg (fun T : CValue →L[ℂ] CValue => T z) (hWadd (-θ) θ)
    simpa [hW0] using hh.symm
  have he : ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa [mul_comm] using (Complex.exp_mul_I (θ : ℂ)).symm
  have hphase : Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
      ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ k = 1 := by
    rw [he, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 1 <;> congr 1 <;> push_cast <;> ring
  rw [hG y, hc, hsn, ← hW θ φ, hs, hτ1 _ hd, one_mul, hy2]
  rw [ContinuousLinearMap.map_smul_of_tower, map_smul, hw]
  rw [smul_comm (ξ b), ← smul_assoc, smul_eq_mul, hphase, one_smul]


end Input2TestProfileU502
