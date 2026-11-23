import KerRealCubicalFaceScaling958
import KerRealFixedCutoffs934
set_option autoImplicit false
open scoped ContDiff
noncomputable section
namespace KerRealFaceGreenExpansion962
abbrev Face := Fin 2 → ℝ
abbrev Z := KerRealE1SymbolBridge924.Z
noncomputable def rho (w : Face) : ℝ := Real.sqrt (1 + (w 0)^2 + (w 1)^2)
noncomputable def sign (positive : Bool) : ℝ := if positive then 1 else -1
noncomputable def facePoint (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face) : Z :=
  Fin.insertNth j (sign positive * eps) (eps • w)

theorem sign_sq (positive : Bool) : sign positive ^ 2 = 1 := by
  cases positive <;> norm_num [sign]

theorem one_le_rho (w : Face) : 1 ≤ rho w := by
  unfold rho
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

theorem rho_pos (w : Face) : 0 < rho w := lt_of_lt_of_le one_pos (one_le_rho w)

/-- The inserted coordinate of a face point is the signed offset. -/
theorem facePoint_apply_same (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face) :
    facePoint j positive eps w j = sign positive * eps := by
  simp [facePoint]

/-- The remaining coordinates, in increasing order, are the scaled face coordinates. -/
theorem facePoint_apply_succAbove (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face)
    (i : Fin 2) : facePoint j positive eps w (j.succAbove i) = eps * w i := by
  simp [facePoint]

theorem radiusSq_facePoint (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face) :
    KerRealPuncturedKernel933.radiusSq (facePoint j positive eps w) =
      eps^2 * (1 + (w 0)^2 + (w 1)^2) := by
  unfold KerRealPuncturedKernel933.radiusSq
  rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_two, facePoint_apply_same,
    facePoint_apply_succAbove, facePoint_apply_succAbove]
  linear_combination eps^2 * sign_sq positive

theorem radius_facePoint (j : Fin 3) (positive : Bool) (eps : ℝ) (heps : 0 < eps)
    (w : Face) :
    KerRealPuncturedKernel933.radius (facePoint j positive eps w) = eps * rho w := by
  unfold KerRealPuncturedKernel933.radius
  rw [radiusSq_facePoint, Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps.le]
  rfl

theorem kappa_facePoint (j : Fin 3) (positive : Bool) (eps : ℝ) (heps : 0 < eps)
    (w : Face) :
    eps^2 * sign positive * KerRealPuncturedKernel933.kappa (facePoint j positive eps w) j =
      1 / (4 * Real.pi * (rho w)^3) := by
  unfold KerRealPuncturedKernel933.kappa
  rw [facePoint_apply_same, radius_facePoint j positive eps heps w]
  have hr := rho_pos w
  have hpi := Real.pi_pos
  cases positive <;> simp only [sign] <;> field_simp <;> ring

theorem newtonian_facePoint (j : Fin 3) (positive : Bool) (eps : ℝ) (heps : 0 < eps)
    (w : Face) :
    KerRealPuncturedKernel933.newtonian (facePoint j positive eps w) =
      (4 * Real.pi * (eps * rho w))⁻¹ := by
  unfold KerRealPuncturedKernel933.newtonian
  rw [radius_facePoint j positive eps heps w]

theorem pointwise_face_green
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (eps : ℝ) (heps : 0 < eps) (j : Fin 3) (positive : Bool) (w : Face) :
    eps^2 * sign positive *
        KerRealGreenDifferential954.greenField phi (facePoint j positive eps w) j =
      phi (facePoint j positive eps w) / (4 * Real.pi * (rho w)^3) +
        (eps * sign positive * KerRealE1SymbolBridge924.coordDeriv phi
          (facePoint j positive eps w) j) / (4 * Real.pi * rho w) := by
  have hk := kappa_facePoint j positive eps heps w
  have hN := newtonian_facePoint j positive eps heps w
  simp only [KerRealGreenDifferential954.greenField]
  rw [hN]
  generalize KerRealE1SymbolBridge924.coordDeriv phi (facePoint j positive eps w) j = D at *
  generalize phi (facePoint j positive eps w) = P at *
  generalize KerRealPuncturedKernel933.kappa (facePoint j positive eps w) j = K at *
  have hr := rho_pos w
  have hpi := Real.pi_pos
  have hk' : eps^2 * sign positive * K * P = P / (4 * Real.pi * (rho w)^3) := by
    rw [hk]; ring
  have hD : eps^2 * sign positive * ((4 * Real.pi * (eps * rho w))⁻¹ * D) =
      eps * sign positive * D / (4 * Real.pi * rho w) := by
    field_simp; ring
  rw [mul_add, hD, ← mul_assoc, hk']
  ring

end KerRealFaceGreenExpansion962
