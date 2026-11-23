import ZP2Shadow
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace ZP2RowShadow
open ZP2Shadow CPhysZeroCertificateBasis163
noncomputable def xrow6 : Fin 24 → ℤ := ![0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem xrowZ_6 : ∀ i : Fin 24, (OZ.transpose * XZ) 6 i = xrow6 i := by
  decide +kernel
theorem xrowR_6 (i : Fin 24) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * X) 6 i =
      ((xrow6 i : ℤ) : ℝ) := by
  rw [O_cast, X_cast]
  change ((OZ.transpose.map (Int.cast : ℤ → ℝ) * XZ.map (Int.cast : ℤ → ℝ)) : Mat24) 6 i = _
  rw [← map_mul_cast]
  change (((OZ.transpose * XZ) 6 i : ℤ) : ℝ) = _
  rw [xrowZ_6]
noncomputable def gcol6 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem gcolZ_6 : ∀ i : Fin 24, (G2Z * OZ) i 6 = gcol6 i := by
  decide +kernel
theorem gcolR_6 (i : Fin 24) :
    (G * CPhysZeroFixedCorrection169Application.basis) i 6 =
      (1/2:ℝ) * ((gcol6 i : ℤ) : ℝ) := by
  rw [G_cast, O_cast, Matrix.smul_mul, ← map_mul_cast]
  change (1/2:ℝ) * (((G2Z * OZ) i 6 : ℤ) : ℝ) = _
  rw [gcolZ_6]
noncomputable def xrow7 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem xrowZ_7 : ∀ i : Fin 24, (OZ.transpose * XZ) 7 i = xrow7 i := by
  decide +kernel
theorem xrowR_7 (i : Fin 24) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * X) 7 i =
      ((xrow7 i : ℤ) : ℝ) := by
  rw [O_cast, X_cast]
  change ((OZ.transpose.map (Int.cast : ℤ → ℝ) * XZ.map (Int.cast : ℤ → ℝ)) : Mat24) 7 i = _
  rw [← map_mul_cast]
  change (((OZ.transpose * XZ) 7 i : ℤ) : ℝ) = _
  rw [xrowZ_7]
noncomputable def gcol7 : Fin 24 → ℤ := ![0,0,-2,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem gcolZ_7 : ∀ i : Fin 24, (G2Z * OZ) i 7 = gcol7 i := by
  decide +kernel
theorem gcolR_7 (i : Fin 24) :
    (G * CPhysZeroFixedCorrection169Application.basis) i 7 =
      (1/2:ℝ) * ((gcol7 i : ℤ) : ℝ) := by
  rw [G_cast, O_cast, Matrix.smul_mul, ← map_mul_cast]
  change (1/2:ℝ) * (((G2Z * OZ) i 7 : ℤ) : ℝ) = _
  rw [gcolZ_7]
noncomputable def xrow12 : Fin 24 → ℤ := ![0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem xrowZ_12 : ∀ i : Fin 24, (OZ.transpose * XZ) 12 i = xrow12 i := by
  decide +kernel
theorem xrowR_12 (i : Fin 24) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * X) 12 i =
      ((xrow12 i : ℤ) : ℝ) := by
  rw [O_cast, X_cast]
  change ((OZ.transpose.map (Int.cast : ℤ → ℝ) * XZ.map (Int.cast : ℤ → ℝ)) : Mat24) 12 i = _
  rw [← map_mul_cast]
  change (((OZ.transpose * XZ) 12 i : ℤ) : ℝ) = _
  rw [xrowZ_12]
noncomputable def gcol12 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem gcolZ_12 : ∀ i : Fin 24, (G2Z * OZ) i 12 = gcol12 i := by
  decide +kernel
theorem gcolR_12 (i : Fin 24) :
    (G * CPhysZeroFixedCorrection169Application.basis) i 12 =
      (1/2:ℝ) * ((gcol12 i : ℤ) : ℝ) := by
  rw [G_cast, O_cast, Matrix.smul_mul, ← map_mul_cast]
  change (1/2:ℝ) * (((G2Z * OZ) i 12 : ℤ) : ℝ) = _
  rw [gcolZ_12]
noncomputable def xrow13 : Fin 24 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0]
theorem xrowZ_13 : ∀ i : Fin 24, (OZ.transpose * XZ) 13 i = xrow13 i := by
  decide +kernel
theorem xrowR_13 (i : Fin 24) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * X) 13 i =
      ((xrow13 i : ℤ) : ℝ) := by
  rw [O_cast, X_cast]
  change ((OZ.transpose.map (Int.cast : ℤ → ℝ) * XZ.map (Int.cast : ℤ → ℝ)) : Mat24) 13 i = _
  rw [← map_mul_cast]
  change (((OZ.transpose * XZ) 13 i : ℤ) : ℝ) = _
  rw [xrowZ_13]
noncomputable def gcol13 : Fin 24 → ℤ := ![0,-2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem gcolZ_13 : ∀ i : Fin 24, (G2Z * OZ) i 13 = gcol13 i := by
  decide +kernel
theorem gcolR_13 (i : Fin 24) :
    (G * CPhysZeroFixedCorrection169Application.basis) i 13 =
      (1/2:ℝ) * ((gcol13 i : ℤ) : ℝ) := by
  rw [G_cast, O_cast, Matrix.smul_mul, ← map_mul_cast]
  change (1/2:ℝ) * (((G2Z * OZ) i 13 : ℤ) : ℝ) = _
  rw [gcolZ_13]
end ZP2RowShadow
