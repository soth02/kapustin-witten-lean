import CPhysDomainNetCurrentPoleLimit127
import Mathlib.Data.Matrix.ConjTranspose

set_option autoImplicit false
open scoped BigOperators Matrix
open Filter
namespace CPhysOutputCurrentIdentification144
open KWCPhys363

/-- Complexification of a real 24×24 matrix, entrywise. -/
noncomputable abbrev cx (B : Mat24) : Matrix (Fin 24) (Fin 24) ℂ :=
  B.map (fun x : ℝ => (x : ℂ))

theorem mv_eq_mulVec (B : Mat24) (v : C24) : mv B v = cx B *ᵥ v := by
  funext i
  simp [mv, cx, Matrix.mulVec, dotProduct, Matrix.map_apply]

theorem cx_mul (A B : Mat24) : cx (A * B) = cx A * cx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem cx_add (A B : Mat24) : cx (A + B) = cx A + cx B := by
  ext i j; simp [cx]

theorem cx_sub (A B : Mat24) : cx (A - B) = cx A - cx B := by
  ext i j; simp [cx]

theorem cx_smul (r : ℝ) (A : Mat24) : cx (r • A) = (r : ℂ) • cx A := by
  ext i j; simp [cx]

theorem cx_one : cx (1 : Mat24) = 1 := by
  ext i j; simp [cx, Matrix.one_apply]; split_ifs <;> simp

/-- Finite double-sum rearrangement: the quadratic form is the first-slot-conjugated
pairing of `u` with `K *ᵥ u`. -/
theorem double_sum_eq (K : Matrix (Fin 24) (Fin 24) ℂ) (u : C24) :
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * K i j * u j) =
      ∑ i : Fin 24, starRingEnd ℂ (u i) * (K *ᵥ u) i := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rfl

theorem angular_eq (n : ℤ) (g : P) (h : ℝ) :
    angular n g h = (Complex.I * (n : ℂ)) • extend g h + cx G *ᵥ extend g h := by
  funext k
  simp [angular, ← mv_eq_mulVec, smul_eq_mul]

theorem matrix_current_eq_vector_current
    (n : ℤ) (g : P) (h : ℝ) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u)
    let u : C24 := extend g h
    let f : C24 := angular n g h + (a h : ℂ) • mv L u
    let z : C24 := mv (M h).transpose (mv (C h) f + mv (V0 h) u) -
      (1 / 2 : ℂ) • u
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (u i) * K h i j * u j).re =
    (∑ i : Fin 24, starRingEnd ℂ (u i) *
      (((s h : ℂ) • mv X z) i)).re := by
  intro B R Z Xc K u f z
  have hZ : Z h = cx (R h) + (Complex.I * (n : ℂ)) • cx (B h) := by
    ext i j; simp [Z, cx, Matrix.map_apply, smul_eq_mul]
  have hXc : Xc = cx X := rfl
  have hR : cx (R h) = cx (B h) * (cx G + (a h : ℂ) • cx L) +
      cx (M h).transpose * cx (V0 h) - (1 / 2 : ℂ) • 1 := by
    simp only [R, cx_sub, cx_add, cx_mul, cx_smul, cx_one]
    norm_num
  have hB : cx (B h) = cx (M h).transpose * cx (C h) := cx_mul _ _
  have hz : Z h *ᵥ u = z := by
    simp only [z, f, angular_eq, mv_eq_mulVec, hZ, hR, hB]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.one_mulVec, Matrix.mul_add, Matrix.mul_smul]
    abel
  have hK : K h *ᵥ u = (s h : ℂ) • mv X z := by
    simp only [K, Matrix.smul_mulVec_assoc, ← Matrix.mulVec_mulVec, hz, hXc,
      mv_eq_mulVec]
  rw [double_sum_eq, hK]

theorem matrix_current_pole_limit
    (n : ℤ) (g : P) (hg : Dn n g) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u)
    Tendsto
      (fun h : ℝ => (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * K h i j * extend g h j).re)
      (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ)) := by
  intro B R Z Xc K
  refine (CPhysDomainNetCurrentPoleLimit127.domain_net_current_pole_limit n g hg).congr ?_
  intro h
  exact (matrix_current_eq_vector_current n g h).symm
end CPhysOutputCurrentIdentification144
