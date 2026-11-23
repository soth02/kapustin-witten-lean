import CPhysOutputHermitianSymmetries134
import CPhysCurrentCoefficientDerivative146

set_option autoImplicit false
open scoped Matrix
noncomputable section
open KWCPhys363
namespace CPhysZeroMeridianCurrentClearing175
open CPhysOutputHermitianSymmetries134 (lift)

theorem zjc179_matrix_cast (A : Mat24) :
    (fun i j => (A i j : ℂ)) = lift A := rfl

theorem zjc179_lift_one : lift (1 : Mat24) = (1 : Matrix (Fin 24) (Fin 24) ℂ) := by
  ext i j
  simp [lift, Matrix.one_apply]

theorem zjc179_current_cast (i j : Fin 24) :
    (fun u : ℝ => ((s u : ℂ) • (lift X * lift (CPhysOutputHermitianSymmetries134.R u))) i j) =
    (fun u : ℝ => ((s u * (X * CPhysOutputHermitianSymmetries134.R u) i j : ℝ) : ℂ)) := by
  funext u
  rw [← CPhysOutputHermitianSymmetries134.lift_mul,
    ← CPhysOutputHermitianSymmetries134.lift_smul]
  rfl

/-- The ordered real specialization of the attained KDI derivative. -/
noncomputable def realDerivative (h : ℝ) : Mat24 :=
  let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
  let Tt : Mat24 := kr Kmat2 adT
  let bs := -2 * h ^ 2 * q h - p h * (q h + 2 * h ^ 2 / 3)
  let cs := 6 * h ^ 2 * q h - (1 + 3 * h ^ 2) * (q h + 2 * h ^ 2 / 3)
  (X * Y - (h / s h) • Y) * (G + a h • L) +
    (h • (X * Y) + s h • Y) * ((16 * h / (3 * q h ^ 2)) • L) +
    ((-2 * h) • (1 : Mat24) + ((1 - 2 * h ^ 2) / s h) • X) * V0 h +
    (p h • (1 : Mat24) + (h * s h) • X) *
      ((bs / (h * q h) ^ 2) • Tx + (cs / (h * q h) ^ 2) • Tt) +
    (h / (2 * s h)) • X

theorem real_current_entry_hasDerivAt
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (i j : Fin 24) :
    HasDerivAt (fun u : ℝ => s u * (X * CPhysOutputHermitianSymmetries134.R u) i j)
      (realDerivative h i j) h := by
  have dc := CPhysCurrentCoefficientDerivative146.literal_current_entry_hasDerivAt
    0 h hh0 hh1 i j
  have hb : (-2 * h) * h * q h - p h * (q h + h * (2 * h / 3)) =
      -2 * h ^ 2 * q h - p h * (q h + 2 * h ^ 2 / 3) := by ring
  have hc : 6 * h ^ 2 * q h - (1 + 3 * h ^ 2) * (q h + h * (2 * h / 3)) =
      6 * h ^ 2 * q h - (1 + 3 * h ^ 2) * (q h + 2 * h ^ 2 / 3) := by ring
  dsimp only at dc
  rw [hb, hc] at dc
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, zero_smul, zero_add] at dc
  have hR (u : ℝ) :
      (M u).transpose * C u * (G + a u • L) +
        (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24) =
      CPhysOutputHermitianSymmetries134.R u := rfl
  simp only [hR] at dc
  rw [zjc179_matrix_cast X, zjc179_matrix_cast Y,
    zjc179_matrix_cast G, zjc179_matrix_cast L,
    zjc179_matrix_cast (V0 h)] at dc
  have hvp : (fun k l =>
      (((-2 * h ^ 2 * q h - p h * (q h + 2 * h ^ 2 / 3)) /
        (h * q h) ^ 2 * (kr Kmat0 adXf + kr Kmat1 adYf) k l +
      (6 * h ^ 2 * q h - (1 + 3 * h ^ 2) * (q h + 2 * h ^ 2 / 3)) /
        (h * q h) ^ 2 * kr Kmat2 adT k l : ℝ) : ℂ)) =
      lift (((-2 * h ^ 2 * q h - p h * (q h + 2 * h ^ 2 / 3)) /
        (h * q h) ^ 2) • (kr Kmat0 adXf + kr Kmat1 adYf) +
      ((6 * h ^ 2 * q h - (1 + 3 * h ^ 2) * (q h + 2 * h ^ 2 / 3)) /
        (h * q h) ^ 2) • kr Kmat2 adT) := rfl
  rw [hvp, ← zjc179_lift_one] at dc
  simp only [zjc179_matrix_cast] at dc
  rw [zjc179_current_cast] at dc
  simp only [← CPhysOutputHermitianSymmetries134.lift_mul,
    ← CPhysOutputHermitianSymmetries134.lift_smul,
    ← CPhysOutputHermitianSymmetries134.lift_add,
    ← CPhysOutputHermitianSymmetries134.lift_sub] at dc
  have dc' : HasDerivAt
      (fun u : ℝ => ((s u * (X * CPhysOutputHermitianSymmetries134.R u) i j : ℝ) : ℂ))
      ((realDerivative h i j : ℝ) : ℂ) h := by
    exact dc
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt h dc')

theorem H_eq (h : ℝ) :
    q h • G - (2 * p h) • L = q h • (G + a h • L) := by
  simp only [smul_add, smul_smul]
  have ha : q h * a h = -(2 * p h) := by
    unfold a
    field_simp [CPhysCurrentCoefficientDerivative146.q_ne_zero h]
    <;> ring
  rw [ha]
  module

theorem B0_eq (h : ℝ) (hh0 : 0 < h) :
    p h • (kr Kmat0 adXf + kr Kmat1 adYf) +
      (1 + 3 * h ^ 2) • kr Kmat2 adT = (h * q h) • V0 h := by
  have hq : h * q h ≠ 0 := mul_ne_zero (ne_of_gt hh0)
    (CPhysCurrentCoefficientDerivative146.q_ne_zero h)
  simp only [V0, smul_add, smul_smul, mul_div_cancel₀ _ hq]

theorem literal_zero_current_meridian_clearing
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
    let Tt : Mat24 := kr Kmat2 adT
    let H : Mat24 := q h • G - (2 * p h) • L
    let B0 : Mat24 := p h • Tx + (1 + 3 * h ^ 2) • Tt
    let bs : ℝ := -2 * h ^ 2 * q h - p h * (q h + 2 * h ^ 2 / 3)
    let cs : ℝ := 6 * h ^ 2 * q h -
      (1 + 3 * h ^ 2) * (q h + 2 * h ^ 2 / 3)
    let Jc : Mat24 :=
      (h ^ 2 * (s h) ^ 2 * q h) • (X * Y * H) -
        (h ^ 3 * s h * q h) • (Y * H) +
        ((16 / 3 : ℝ) * h ^ 3 * (s h) ^ 2) •
          ((h • (X * Y) + s h • Y) * L) -
        (2 * h ^ 2 * (s h) ^ 2 * q h) • B0 +
        (h * s h * q h * (1 - 2 * h ^ 2)) • (X * B0) +
        (s h) ^ 2 • ((p h • (1 : Mat24) + (h * s h) • X) *
          (bs • Tx + cs • Tt)) +
        (h ^ 3 * s h * (q h) ^ 2 / 2) • X
    let Kp : Mat24 := fun i j =>
      deriv (fun u : ℝ =>
        s u * (X * CPhysOutputHermitianSymmetries134.R u) i j) h
    Jc = (h ^ 2 * (s h) ^ 2 * (q h) ^ 2) • Kp := by
  intro Tx Tt H B0 bs cs Jc Kp
  have hk : Kp = realDerivative h := by
    ext i j
    exact (real_current_entry_hasDerivAt h hh0 hh1 i j).deriv
  rw [hk]
  dsimp only [Jc, H, B0, Tx, Tt, bs, cs]
  rw [H_eq, B0_eq h hh0]
  unfold realDerivative
  have hn := ne_of_gt hh0
  have hs := CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1
  have hq := CPhysCurrentCoefficientDerivative146.q_ne_zero h
  simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, one_mul, mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

end CPhysZeroMeridianCurrentClearing175
