import ZP2Shadow
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace ZP2Expansion
open ZP2Shadow CPhysZeroCertificateBasis163
noncomputable def f0 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  2*t^2*k
noncomputable def f1 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  (-t*b*k)
noncomputable def f2 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  (-24*t^2*b^2)
noncomputable def f3 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  12*t*b^3
noncomputable def f4 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  6*t*b^3
noncomputable def f5 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  6*t*b*(r^2+12*t^2)
noncomputable def f6 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  (-3*b^4)
noncomputable def f7 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  (-3*b^2*(r^2+12*t^2))
noncomputable def f8 (t : ℝ) : ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  (-t*b*k)
noncomputable def expansion (t : ℝ) : Mat24 :=
  f0 t • ((MZ 0).map (Int.cast : ℤ → ℝ)) +
  f1 t • ((MZ 1).map (Int.cast : ℤ → ℝ)) +
  f2 t • ((MZ 2).map (Int.cast : ℤ → ℝ)) +
  f3 t • ((MZ 3).map (Int.cast : ℤ → ℝ)) +
  f4 t • ((MZ 4).map (Int.cast : ℤ → ℝ)) +
  f5 t • ((MZ 5).map (Int.cast : ℤ → ℝ)) +
  f6 t • ((MZ 6).map (Int.cast : ℤ → ℝ)) +
  f7 t • ((MZ 7).map (Int.cast : ℤ → ℝ)) +
  f8 t • ((MZ 8).map (Int.cast : ℤ → ℝ))

theorem G2_cast : G2Z.map (Int.cast : ℤ → ℝ) = (2:ℝ) • G := by
  rw [G_cast, smul_smul]
  norm_num
theorem I_cast : (1 : Matrix (Fin 24) (Fin 24) ℤ).map (Int.cast : ℤ → ℝ) = (1:Mat24) := by
  ext i j
  simp [Matrix.map_apply, Matrix.one_apply]
theorem numerator_expansion (t : ℝ) :
    CPhysZeroCurrentDerivativeClearing168.numerator t = expansion t := by
  dsimp only [expansion, MZ, Matrix.cons_val]
  simp only [map_mul_cast, I_cast]
  rw [← X_cast, ← Y_cast, ← L_cast, G2_cast, ← Vxy_cast, ← VT_cast]
  simp only [CPhysZeroCurrentDerivativeClearing168.numerator,
    CPhysZeroCurrentDerivativeClearing168.Pf,
    CPhysZeroCurrentDerivativeClearing168.Ff,
    CPhysZeroCurrentDerivativeClearing168.Jf,
    CPhysZeroCurrentDerivativeClearing168.Tf,
    CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap,
    CPhysZeroCurrentDerivativeClearing168.rho,
    f0,f1,f2,f3,f4,f5,f6,f7,f8,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem actionR_6_0 (i : Fin 24) :
    ((MZ 0).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_0 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 0 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_0]

theorem actionR_6_1 (i : Fin 24) :
    ((MZ 1).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_1 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 1 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_1]

theorem actionR_6_2 (i : Fin 24) :
    ((MZ 2).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_2 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 2 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_2]

theorem actionR_6_3 (i : Fin 24) :
    ((MZ 3).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_3 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 3 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_3]

theorem actionR_6_4 (i : Fin 24) :
    ((MZ 4).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_4 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 4 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_4]

theorem actionR_6_5 (i : Fin 24) :
    ((MZ 5).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_5 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 5 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_5]

theorem actionR_6_6 (i : Fin 24) :
    ((MZ 6).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_6 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 6 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_6]

theorem actionR_6_7 (i : Fin 24) :
    ((MZ 7).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_7 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 7 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_7]

theorem actionR_6_8 (i : Fin 24) :
    ((MZ 8).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
        ((col_6_8 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 8 * OZ) i 6 : ℤ) : ℝ) = _
  rw [action_6_8]

theorem column_6 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numerator t *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
      f0 t * ((col_6_0 i : ℤ) : ℝ) +
      f1 t * ((col_6_1 i : ℤ) : ℝ) +
      f2 t * ((col_6_2 i : ℤ) : ℝ) +
      f3 t * ((col_6_3 i : ℤ) : ℝ) +
      f4 t * ((col_6_4 i : ℤ) : ℝ) +
      f5 t * ((col_6_5 i : ℤ) : ℝ) +
      f6 t * ((col_6_6 i : ℤ) : ℝ) +
      f7 t * ((col_6_7 i : ℤ) : ℝ) +
      f8 t * ((col_6_8 i : ℤ) : ℝ) := by
  rw [numerator_expansion]
  simp only [expansion, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_6_0, actionR_6_1, actionR_6_2, actionR_6_3, actionR_6_4, actionR_6_5, actionR_6_6, actionR_6_7, actionR_6_8]

theorem actionR_7_0 (i : Fin 24) :
    ((MZ 0).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_0 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 0 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_0]

theorem actionR_7_1 (i : Fin 24) :
    ((MZ 1).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_1 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 1 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_1]

theorem actionR_7_2 (i : Fin 24) :
    ((MZ 2).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_2 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 2 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_2]

theorem actionR_7_3 (i : Fin 24) :
    ((MZ 3).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_3 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 3 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_3]

theorem actionR_7_4 (i : Fin 24) :
    ((MZ 4).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_4 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 4 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_4]

theorem actionR_7_5 (i : Fin 24) :
    ((MZ 5).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_5 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 5 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_5]

theorem actionR_7_6 (i : Fin 24) :
    ((MZ 6).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_6 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 6 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_6]

theorem actionR_7_7 (i : Fin 24) :
    ((MZ 7).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_7 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 7 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_7]

theorem actionR_7_8 (i : Fin 24) :
    ((MZ 8).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
        ((col_7_8 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 8 * OZ) i 7 : ℤ) : ℝ) = _
  rw [action_7_8]

theorem column_7 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numerator t *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
      f0 t * ((col_7_0 i : ℤ) : ℝ) +
      f1 t * ((col_7_1 i : ℤ) : ℝ) +
      f2 t * ((col_7_2 i : ℤ) : ℝ) +
      f3 t * ((col_7_3 i : ℤ) : ℝ) +
      f4 t * ((col_7_4 i : ℤ) : ℝ) +
      f5 t * ((col_7_5 i : ℤ) : ℝ) +
      f6 t * ((col_7_6 i : ℤ) : ℝ) +
      f7 t * ((col_7_7 i : ℤ) : ℝ) +
      f8 t * ((col_7_8 i : ℤ) : ℝ) := by
  rw [numerator_expansion]
  simp only [expansion, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_7_0, actionR_7_1, actionR_7_2, actionR_7_3, actionR_7_4, actionR_7_5, actionR_7_6, actionR_7_7, actionR_7_8]

theorem actionR_12_0 (i : Fin 24) :
    ((MZ 0).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_0 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 0 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_0]

theorem actionR_12_1 (i : Fin 24) :
    ((MZ 1).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_1 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 1 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_1]

theorem actionR_12_2 (i : Fin 24) :
    ((MZ 2).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_2 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 2 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_2]

theorem actionR_12_3 (i : Fin 24) :
    ((MZ 3).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_3 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 3 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_3]

theorem actionR_12_4 (i : Fin 24) :
    ((MZ 4).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_4 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 4 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_4]

theorem actionR_12_5 (i : Fin 24) :
    ((MZ 5).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_5 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 5 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_5]

theorem actionR_12_6 (i : Fin 24) :
    ((MZ 6).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_6 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 6 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_6]

theorem actionR_12_7 (i : Fin 24) :
    ((MZ 7).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_7 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 7 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_7]

theorem actionR_12_8 (i : Fin 24) :
    ((MZ 8).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
        ((col_12_8 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 8 * OZ) i 12 : ℤ) : ℝ) = _
  rw [action_12_8]

theorem column_12 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numerator t *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
      f0 t * ((col_12_0 i : ℤ) : ℝ) +
      f1 t * ((col_12_1 i : ℤ) : ℝ) +
      f2 t * ((col_12_2 i : ℤ) : ℝ) +
      f3 t * ((col_12_3 i : ℤ) : ℝ) +
      f4 t * ((col_12_4 i : ℤ) : ℝ) +
      f5 t * ((col_12_5 i : ℤ) : ℝ) +
      f6 t * ((col_12_6 i : ℤ) : ℝ) +
      f7 t * ((col_12_7 i : ℤ) : ℝ) +
      f8 t * ((col_12_8 i : ℤ) : ℝ) := by
  rw [numerator_expansion]
  simp only [expansion, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_12_0, actionR_12_1, actionR_12_2, actionR_12_3, actionR_12_4, actionR_12_5, actionR_12_6, actionR_12_7, actionR_12_8]

theorem actionR_13_0 (i : Fin 24) :
    ((MZ 0).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_0 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 0 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_0]

theorem actionR_13_1 (i : Fin 24) :
    ((MZ 1).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_1 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 1 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_1]

theorem actionR_13_2 (i : Fin 24) :
    ((MZ 2).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_2 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 2 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_2]

theorem actionR_13_3 (i : Fin 24) :
    ((MZ 3).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_3 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 3 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_3]

theorem actionR_13_4 (i : Fin 24) :
    ((MZ 4).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_4 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 4 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_4]

theorem actionR_13_5 (i : Fin 24) :
    ((MZ 5).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_5 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 5 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_5]

theorem actionR_13_6 (i : Fin 24) :
    ((MZ 6).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_6 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 6 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_6]

theorem actionR_13_7 (i : Fin 24) :
    ((MZ 7).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_7 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 7 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_7]

theorem actionR_13_8 (i : Fin 24) :
    ((MZ 8).map (Int.cast : ℤ → ℝ) *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
        ((col_13_8 i : ℤ) : ℝ) := by
  rw [O_cast, ← map_mul_cast]
  change (((MZ 8 * OZ) i 13 : ℤ) : ℝ) = _
  rw [action_13_8]

theorem column_13 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numerator t *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
      f0 t * ((col_13_0 i : ℤ) : ℝ) +
      f1 t * ((col_13_1 i : ℤ) : ℝ) +
      f2 t * ((col_13_2 i : ℤ) : ℝ) +
      f3 t * ((col_13_3 i : ℤ) : ℝ) +
      f4 t * ((col_13_4 i : ℤ) : ℝ) +
      f5 t * ((col_13_5 i : ℤ) : ℝ) +
      f6 t * ((col_13_6 i : ℤ) : ℝ) +
      f7 t * ((col_13_7 i : ℤ) : ℝ) +
      f8 t * ((col_13_8 i : ℤ) : ℝ) := by
  rw [numerator_expansion]
  simp only [expansion, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_13_0, actionR_13_1, actionR_13_2, actionR_13_3, actionR_13_4, actionR_13_5, actionR_13_6, actionR_13_7, actionR_13_8]

noncomputable def fp0 (t : ℝ) : ℝ := (12*t^1) + (80*t^3) + (36*t^5)
noncomputable def fp1 (t : ℝ) : ℝ := (-3) + (-21*t^2) + (35*t^4) + (21*t^6)
noncomputable def fp2 (t : ℝ) : ℝ := (-48*t^1) + (192*t^3) + (-144*t^5)
noncomputable def fp3 (t : ℝ) : ℝ := (12) + (-108*t^2) + (180*t^4) + (-84*t^6)
noncomputable def fp4 (t : ℝ) : ℝ := (6) + (-54*t^2) + (90*t^4) + (-42*t^6)
noncomputable def fp5 (t : ℝ) : ℝ := (6) + (234*t^2) + (-390*t^4) + (-42*t^6)
noncomputable def fp6 (t : ℝ) : ℝ := (24*t^1) + (-72*t^3) + (72*t^5) + (-24*t^7)
noncomputable def fp7 (t : ℝ) : ℝ := (-72*t^1) + (312*t^3) + (-216*t^5) + (-24*t^7)
noncomputable def fp8 (t : ℝ) : ℝ := (-3) + (-21*t^2) + (35*t^4) + (21*t^6)
noncomputable def expansionp (t : ℝ) : Mat24 :=
  fp0 t • ((MZ 0).map (Int.cast : ℤ → ℝ)) +
  fp1 t • ((MZ 1).map (Int.cast : ℤ → ℝ)) +
  fp2 t • ((MZ 2).map (Int.cast : ℤ → ℝ)) +
  fp3 t • ((MZ 3).map (Int.cast : ℤ → ℝ)) +
  fp4 t • ((MZ 4).map (Int.cast : ℤ → ℝ)) +
  fp5 t • ((MZ 5).map (Int.cast : ℤ → ℝ)) +
  fp6 t • ((MZ 6).map (Int.cast : ℤ → ℝ)) +
  fp7 t • ((MZ 7).map (Int.cast : ℤ → ℝ)) +
  fp8 t • ((MZ 8).map (Int.cast : ℤ → ℝ))
theorem numeratorp_expansion (t : ℝ) :
    CPhysZeroCurrentDerivativeClearing168.numeratorp t = expansionp t := by
  dsimp only [expansionp, MZ, Matrix.cons_val]
  simp only [map_mul_cast, I_cast]
  rw [← X_cast, ← Y_cast, ← L_cast, G2_cast, ← Vxy_cast, ← VT_cast]
  simp only [CPhysZeroCurrentDerivativeClearing168.numeratorp,
    CPhysZeroCurrentDerivativeClearing168.Pf,
    CPhysZeroCurrentDerivativeClearing168.Ppf,
    CPhysZeroCurrentDerivativeClearing168.Ff,
    CPhysZeroCurrentDerivativeClearing168.Fpf,
    CPhysZeroCurrentDerivativeClearing168.Jf,
    CPhysZeroCurrentDerivativeClearing168.Jpf,
    CPhysZeroCurrentDerivativeClearing168.Tf,
    CPhysZeroCurrentDerivativeClearing168.Tpf,
    CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap,
    CPhysZeroCurrentDerivativeClearing168.kapp,
    CPhysZeroCurrentDerivativeClearing168.rho,
    fp0,fp1,fp2,fp3,fp4,fp5,fp6,fp7,fp8,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_add, smul_sub, smul_smul, two_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring
theorem columnp_6 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numeratorp t *
      CPhysZeroFixedCorrection169Application.basis) i 6 =
      fp0 t * ((col_6_0 i : ℤ) : ℝ) +
      fp1 t * ((col_6_1 i : ℤ) : ℝ) +
      fp2 t * ((col_6_2 i : ℤ) : ℝ) +
      fp3 t * ((col_6_3 i : ℤ) : ℝ) +
      fp4 t * ((col_6_4 i : ℤ) : ℝ) +
      fp5 t * ((col_6_5 i : ℤ) : ℝ) +
      fp6 t * ((col_6_6 i : ℤ) : ℝ) +
      fp7 t * ((col_6_7 i : ℤ) : ℝ) +
      fp8 t * ((col_6_8 i : ℤ) : ℝ) := by
  rw [numeratorp_expansion]
  simp only [expansionp, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_6_0, actionR_6_1, actionR_6_2, actionR_6_3, actionR_6_4, actionR_6_5, actionR_6_6, actionR_6_7, actionR_6_8]
theorem columnp_7 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numeratorp t *
      CPhysZeroFixedCorrection169Application.basis) i 7 =
      fp0 t * ((col_7_0 i : ℤ) : ℝ) +
      fp1 t * ((col_7_1 i : ℤ) : ℝ) +
      fp2 t * ((col_7_2 i : ℤ) : ℝ) +
      fp3 t * ((col_7_3 i : ℤ) : ℝ) +
      fp4 t * ((col_7_4 i : ℤ) : ℝ) +
      fp5 t * ((col_7_5 i : ℤ) : ℝ) +
      fp6 t * ((col_7_6 i : ℤ) : ℝ) +
      fp7 t * ((col_7_7 i : ℤ) : ℝ) +
      fp8 t * ((col_7_8 i : ℤ) : ℝ) := by
  rw [numeratorp_expansion]
  simp only [expansionp, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_7_0, actionR_7_1, actionR_7_2, actionR_7_3, actionR_7_4, actionR_7_5, actionR_7_6, actionR_7_7, actionR_7_8]
theorem columnp_12 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numeratorp t *
      CPhysZeroFixedCorrection169Application.basis) i 12 =
      fp0 t * ((col_12_0 i : ℤ) : ℝ) +
      fp1 t * ((col_12_1 i : ℤ) : ℝ) +
      fp2 t * ((col_12_2 i : ℤ) : ℝ) +
      fp3 t * ((col_12_3 i : ℤ) : ℝ) +
      fp4 t * ((col_12_4 i : ℤ) : ℝ) +
      fp5 t * ((col_12_5 i : ℤ) : ℝ) +
      fp6 t * ((col_12_6 i : ℤ) : ℝ) +
      fp7 t * ((col_12_7 i : ℤ) : ℝ) +
      fp8 t * ((col_12_8 i : ℤ) : ℝ) := by
  rw [numeratorp_expansion]
  simp only [expansionp, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_12_0, actionR_12_1, actionR_12_2, actionR_12_3, actionR_12_4, actionR_12_5, actionR_12_6, actionR_12_7, actionR_12_8]
theorem columnp_13 (t : ℝ) (i : Fin 24) :
    (CPhysZeroCurrentDerivativeClearing168.numeratorp t *
      CPhysZeroFixedCorrection169Application.basis) i 13 =
      fp0 t * ((col_13_0 i : ℤ) : ℝ) +
      fp1 t * ((col_13_1 i : ℤ) : ℝ) +
      fp2 t * ((col_13_2 i : ℤ) : ℝ) +
      fp3 t * ((col_13_3 i : ℤ) : ℝ) +
      fp4 t * ((col_13_4 i : ℤ) : ℝ) +
      fp5 t * ((col_13_5 i : ℤ) : ℝ) +
      fp6 t * ((col_13_6 i : ℤ) : ℝ) +
      fp7 t * ((col_13_7 i : ℤ) : ℝ) +
      fp8 t * ((col_13_8 i : ℤ) : ℝ) := by
  rw [numeratorp_expansion]
  simp only [expansionp, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    actionR_13_0, actionR_13_1, actionR_13_2, actionR_13_3, actionR_13_4, actionR_13_5, actionR_13_6, actionR_13_7, actionR_13_8]

end ZP2Expansion
