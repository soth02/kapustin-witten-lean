import KerRealEvenSixRawRows1174

set_option autoImplicit false
noncomputable section
namespace KerRealEvenSixNormalForm1177
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open KerRealOddFourCurrent902 KerRealEvenSixRawRows1174

/-- The literal 24-slot output space (`KWA3OutputL2.OutputValue` is reducibly this type). -/
abbrev O24 := EuclideanSpace ℝ (Fin 8 × Fin 3)
/-- The six orthonormal sector-2 coordinates `A, B, Cc, D, f, k = co 2 0..5`. -/
abbrev E6 := EuclideanSpace ℝ (Fin 6)

noncomputable def coeff2 (f : Field) (z : SpatialPoint) : E6 :=
  (WithLp.equiv 2 _).symm (fun k : Fin 6 => co 2 k.val f z)

/-- `symbolRows2 j r k`: coefficient of `∂_j (co 2 k f)` (`j = 0,1,2 = x,w,y`) in entry `r` of
`residualsEven6` (entries `r0, r4, r5, -r5, r4, r10, r11, r11, -r10, r15, r18, r21`). -/
noncomputable def symbolRows2 : Fin 3 → Fin 12 → Fin 6 → ℝ :=
  ![ -- j = 0 (x)
     ![![1, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, -(Real.sqrt 2)⁻¹],
       ![0, 0, 0, 0, (Real.sqrt 2)⁻¹, 0],
       ![0, 0, 0, 0, (Real.sqrt 2)⁻¹, 0],
       ![0, 0, 0, 0, 0, (Real.sqrt 2)⁻¹],
       ![0, 0, 0, -1, 0, 0],
       ![0, 0, -1, 0, 0, 0],
       ![0, 1, 0, 0, 0, 0]],
     -- j = 1 (w)
     ![![0, 1, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, -(Real.sqrt 2)⁻¹, 0],
       ![0, 0, 0, 0, 0, -(Real.sqrt 2)⁻¹],
       ![0, 0, 0, 0, 0, -(Real.sqrt 2)⁻¹],
       ![0, 0, 0, 0, (Real.sqrt 2)⁻¹, 0],
       ![0, 0, 1, 0, 0, 0],
       ![0, 0, 0, -1, 0, 0],
       ![-1, 0, 0, 0, 0, 0]],
     -- j = 2 (y)
     ![![0, 0, 1, 0, 0, 0],
       ![0, 0, 0, 0, 0, (Real.sqrt 2)⁻¹],
       ![0, 0, 0, 0, -(Real.sqrt 2)⁻¹, 0],
       ![0, 0, 0, 0, (Real.sqrt 2)⁻¹, 0],
       ![0, 0, 0, 0, 0, (Real.sqrt 2)⁻¹],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0],
       ![0, -1, 0, 0, 0, 0],
       ![1, 0, 0, 0, 0, 0],
       ![0, 0, 0, -1, 0, 0]]]

/-- The constant 24 × 6 coefficient matrix of `∂_j`, rows placed by `outputTableEven6`
(the 12 zero slots and the 4 signed copies retained). -/
noncomputable def symbolMatrix2 (j : Fin 3) : Matrix (Fin 8 × Fin 3) (Fin 6) ℝ :=
  Matrix.of fun bk k => outputTableEven6 (fun r => symbolRows2 j r k) bk.1 bk.2

/-- The constant principal symbol coefficient of `∂_j`: no data, field or point argument. -/
noncomputable def symbol2 (j : Fin 3) : E6 →L[ℝ] O24 :=
  (Matrix.toEuclideanLin (symbolMatrix2 j)).toContinuousLinearMap

noncomputable def principal2 (F : SpatialPoint → E6) (z : SpatialPoint) : O24 :=
  ∑ j : Fin 3, symbol2 j ((WithLp.equiv 2 _).symm
    (fun k : Fin 6 => spatialCoordDeriv (fun w => F w k) z j))

/-- Zeroth-order coefficients in the Leibniz-expanded spelling of `residualsEven6`:
`h = exp (-U)`, `p = Pr`, `q = Pi`, `g j = gradient (U d) j`, all at `insertTime 0 z`. -/
noncomputable def potentialRows2 (d : Data) (z : SpatialPoint) : Fin 12 → Fin 6 → ℝ :=
  let s := (Real.sqrt 2)⁻¹
  let h := Real.exp (-U d (insertTime 0 z))
  let p := KWTargetApproximation.Pr d (insertTime 0 z)
  let q := KWTargetApproximation.Pi d (insertTime 0 z)
  let g := fun j : Fin 3 => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z)
  ![![0, 0, 0, 0, -(2 * s * h * q), 2 * s * h * p],
    ![0, 0, h * p, h * q, 0, s * g 2],
    ![0, 0, h * q, -(h * p), -(s * g 2), 0],
    ![0, 0, -(h * q), h * p, s * g 2, 0],
    ![0, 0, h * p, h * q, 0, s * g 2],
    ![-(h * p), h * q, 0, 0, -(s * g 1), -(s * g 0)],
    ![-(h * q), -(h * p), 0, 0, s * g 0, -(s * g 1)],
    ![-(h * q), -(h * p), 0, 0, s * g 0, -(s * g 1)],
    ![h * p, -(h * q), 0, 0, s * g 1, s * g 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -(2 * s * h * p), -(2 * s * h * q)]]

noncomputable def potentialMatrix2 (d : Data) (z : SpatialPoint) : Matrix (Fin 8 × Fin 3) (Fin 6) ℝ :=
  Matrix.of fun bk k => outputTableEven6 (fun r => potentialRows2 d z r k) bk.1 bk.2

noncomputable def potential2 (d : Data) (z : SpatialPoint) : E6 →L[ℝ] O24 :=
  (Matrix.toEuclideanLin (potentialMatrix2 d z)).toContinuousLinearMap

/-- Slot form of the normal form: entry `(b,k)` of the right-hand side. -/
theorem normalForm2_apply (d : Data) (f : Field) (z : SpatialPoint) (b : Fin 8) (k : Fin 3) :
    (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (b,k) =
      ∑ j : Fin 3, ∑ i : Fin 6, symbolMatrix2 j (b,k) i * spatialCoordDeriv (co 2 i.val f) z j +
        ∑ i : Fin 6, potentialMatrix2 d z (b,k) i * co 2 i.val f z := by
  simp only [principal2, potential2, symbol2, PiLp.add_apply, Fin.sum_univ_three,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
    WithLp.equiv_symm_pi_apply, Matrix.mulVec, dotProduct, Equiv.apply_symm_apply, coeff2] <;>
    first | rfl | simp

/-- Numeral casts `((i : Fin 6) : ℕ) = i`, used by the slot simp set. -/
theorem val6_0 : (((0 : Fin 6)) : ℕ) = 0 := rfl
theorem val6_1 : (((1 : Fin 6)) : ℕ) = 1 := rfl
theorem val6_2 : (((2 : Fin 6)) : ℕ) = 2 := rfl
theorem val6_3 : (((3 : Fin 6)) : ℕ) = 3 := rfl
theorem val6_4 : (((4 : Fin 6)) : ℕ) = 4 := rfl
theorem val6_5 : (((5 : Fin 6)) : ℕ) = 5 := rfl

theorem nf_slot00 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (0,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (0,0) := by
  rw [hpt_slot00, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot01 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (0,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (0,1) := by
  rw [hpt_slot01, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot02 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (0,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (0,2) := by
  rw [hpt_slot02, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot10 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (1,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (1,0) := by
  rw [hpt_slot10, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot11 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (1,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (1,1) := by
  rw [hpt_slot11, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot12 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (1,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (1,2) := by
  rw [hpt_slot12, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot20 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (2,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (2,0) := by
  rw [hpt_slot20, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot21 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (2,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (2,1) := by
  rw [hpt_slot21, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot22 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (2,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (2,2) := by
  rw [hpt_slot22, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot30 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (3,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (3,0) := by
  rw [hpt_slot30, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot31 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (3,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (3,1) := by
  rw [hpt_slot31, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot32 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (3,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (3,2) := by
  rw [hpt_slot32, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot40 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (4,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (4,0) := by
  rw [hpt_slot40, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot41 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (4,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (4,1) := by
  rw [hpt_slot41, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot42 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (4,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (4,2) := by
  rw [hpt_slot42, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot50 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (5,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (5,0) := by
  rw [hpt_slot50, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot51 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (5,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (5,1) := by
  rw [hpt_slot51, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot52 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (5,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (5,2) := by
  rw [hpt_slot52, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot60 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (6,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (6,0) := by
  rw [hpt_slot60, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot61 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (6,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (6,1) := by
  rw [hpt_slot61, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot62 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (6,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (6,2) := by
  rw [hpt_slot62, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot70 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (7,0) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (7,0) := by
  rw [hpt_slot70, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot71 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (7,1) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (7,1) := by
  rw [hpt_slot71, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

theorem nf_slot72 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (7,2) =
      (principal2 (coeff2 f) z + potential2 d z (coeff2 f z)) (7,2) := by
  rw [hpt_slot72, normalForm2_apply]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, symbolMatrix2, potentialMatrix2, symbolRows2,
    potentialRows2, outputTableEven6, residualsEven6, val6_0, val6_1, val6_2, val6_3, val6_4,
    val6_5] <;> ring

/-- (N1), value form: both sides in `O24 = KWA3OutputL2.OutputValue`. -/
theorem hpt_eq_normalForm2_value (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z = principal2 (coeff2 f) z + potential2 d z (coeff2 f z) := by
  ext p
  rcases p with ⟨b, k⟩
  fin_cases b <;> fin_cases k
  · exact nf_slot00 d f z
  · exact nf_slot01 d f z
  · exact nf_slot02 d f z
  · exact nf_slot10 d f z
  · exact nf_slot11 d f z
  · exact nf_slot12 d f z
  · exact nf_slot20 d f z
  · exact nf_slot21 d f z
  · exact nf_slot22 d f z
  · exact nf_slot30 d f z
  · exact nf_slot31 d f z
  · exact nf_slot32 d f z
  · exact nf_slot40 d f z
  · exact nf_slot41 d f z
  · exact nf_slot42 d f z
  · exact nf_slot50 d f z
  · exact nf_slot51 d f z
  · exact nf_slot52 d f z
  · exact nf_slot60 d f z
  · exact nf_slot61 d f z
  · exact nf_slot62 d f z
  · exact nf_slot70 d f z
  · exact nf_slot71 d f z
  · exact nf_slot72 d f z

/-- (N1) at the literal TARGET spelling. -/
theorem hpt_eq_normalForm2 (d : Data) (f : Field) (z : SpatialPoint) :
    (WithLp.equiv 2 _).symm (Hpt d (decode (proj 2 f)) z) =
      principal2 (coeff2 f) z + potential2 d z (coeff2 f z) :=
  hpt_eq_normalForm2_value d f z

/-- (N2). -/
theorem hpt_zero_iff_normalForm2 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z = 0 ↔ principal2 (coeff2 f) z + potential2 d z (coeff2 f z) = 0 := by
  rw [hpt_eq_normalForm2_value]

end KerRealEvenSixNormalForm1177
