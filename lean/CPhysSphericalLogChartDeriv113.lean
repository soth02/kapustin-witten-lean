import CPhysData
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
namespace CPhysSphericalLogChartDeriv113
theorem spherical_log_chart_fderiv (ξ : Fin 3 → ℝ) (h1 : 0 < ξ 1) (h2 : ξ 1 < 1) :
    ∃ Φ' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (fun ξ : Fin 3 → ℝ => Real.exp (ξ 0) •
          ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
            Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]) Φ' ξ ∧
        |Φ'.det| = Real.exp (3 * ξ 0) := by
  -- s = √(1 - h²) > 0 on the open band 0 < h < 1
  have hpos : 0 < 1 - ξ 1 ^ 2 := by nlinarith
  have hs0 : Real.sqrt (1 - ξ 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hss : Real.sqrt (1 - ξ 1 ^ 2) ^ 2 = 1 - ξ 1 ^ 2 := Real.sq_sqrt hpos.le
  have hu : Real.sqrt (1 - ξ 1 ^ 2) * (Real.sqrt (1 - ξ 1 ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs0
  have htrig : Real.sin (ξ 2) ^ 2 + Real.cos (ξ 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  -- one-variable derivative of h ↦ √(1 - h²)
  have hS : HasDerivAt (fun h : ℝ => Real.sqrt (1 - h ^ 2))
      (-(ξ 1) / Real.sqrt (1 - ξ 1 ^ 2)) (ξ 1) := by
    have := ((hasDerivAt_pow 2 (ξ 1)).const_sub 1).sqrt hpos.ne'
    convert this using 1
    field_simp
    ring
  -- coordinate derivatives on Fin 3 → ℝ
  have hE : HasFDerivAt (fun x : Fin 3 → ℝ => Real.exp (x 0))
      (Real.exp (ξ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) ξ :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 0 ξ).exp
  have hS' : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sqrt (1 - x 1 ^ 2))
      ((-(ξ 1) / Real.sqrt (1 - ξ 1 ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ξ :=
    hS.comp_hasFDerivAt_of_eq ξ (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 1 ξ) rfl
  have hc : HasFDerivAt (fun x : Fin 3 → ℝ => Real.cos (x 2))
      (-Real.sin (ξ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ξ :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 ξ).cos
  have hsn : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sin (x 2))
      (Real.cos (ξ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ξ :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 ξ).sin
  have hh : HasFDerivAt (fun x : Fin 3 → ℝ => x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ξ :=
    hasFDerivAt_apply 1 ξ
  -- the explicit Jacobian matrix: columns e^t e1, e^t e2, e^t e3
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
      Real.exp (ξ 0) * (-(ξ 1) / Real.sqrt (1 - ξ 1 ^ 2)) * Real.cos (ξ 2),
      -(Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2))],
    ![Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2),
      Real.exp (ξ 0) * (-(ξ 1) / Real.sqrt (1 - ξ 1 ^ 2)) * Real.sin (ξ 2),
      Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2)],
    ![Real.exp (ξ 0) * ξ 1, Real.exp (ξ 0), 0]]
  refine ⟨LinearMap.toContinuousLinearMap (Matrix.toLin' M), ?_, ?_⟩
  · refine hasFDerivAt_pi'' (fun i => ?_)
    fin_cases i
    · show HasFDerivAt (fun x : Fin 3 → ℝ =>
          Real.exp (x 0) * (Real.sqrt (1 - x 1 ^ 2) * Real.cos (x 2))) _ ξ
      refine (hE.mul (hS'.mul hc)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · show HasFDerivAt (fun x : Fin 3 → ℝ =>
          Real.exp (x 0) * (Real.sqrt (1 - x 1 ^ 2) * Real.sin (x 2))) _ ξ
      refine (hE.mul (hS'.mul hsn)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · show HasFDerivAt (fun x : Fin 3 → ℝ => Real.exp (x 0) * x 1) _ ξ
      refine (hE.mul hh).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · have hdet : (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).det = M.det := by
      show LinearMap.det (Matrix.toLin' M) = M.det
      exact LinearMap.det_toLin' M
    have hM : M.det = -(Real.exp (ξ 0) ^ 3) := by
      rw [Matrix.det_fin_three]
      have e00 : M 0 0 = Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2) := rfl
      have e01 : M 0 1 = Real.exp (ξ 0) * (-(ξ 1) / Real.sqrt (1 - ξ 1 ^ 2)) * Real.cos (ξ 2) := rfl
      have e02 : M 0 2 = -(Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2)) := rfl
      have e10 : M 1 0 = Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2) := rfl
      have e11 : M 1 1 = Real.exp (ξ 0) * (-(ξ 1) / Real.sqrt (1 - ξ 1 ^ 2)) * Real.sin (ξ 2) := rfl
      have e12 : M 1 2 = Real.exp (ξ 0) * Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2) := rfl
      have e20 : M 2 0 = Real.exp (ξ 0) * ξ 1 := rfl
      have e21 : M 2 1 = Real.exp (ξ 0) := rfl
      have e22 : M 2 2 = 0 := rfl
      rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, div_eq_mul_inv]
      linear_combination (-(Real.exp (ξ 0) ^ 3)) * htrig
        + (-(Real.exp (ξ 0) ^ 3) * (Real.sin (ξ 2) ^ 2 + Real.cos (ξ 2) ^ 2)) * hss
        + (-(Real.exp (ξ 0) ^ 3) * ξ 1 ^ 2 * (Real.sin (ξ 2) ^ 2 + Real.cos (ξ 2) ^ 2)) * hu
    rw [hdet, hM, abs_neg, abs_of_pos (pow_pos (Real.exp_pos _) 3), ← Real.exp_nat_mul]
    norm_num
end CPhysSphericalLogChartDeriv113
