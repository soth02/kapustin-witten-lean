import CPhysOutputCurrentIdentification144
import CPhysRealZeroFixedCorrectionPole174
import CPhysZeroFixedCorrection169Application
set_option autoImplicit false
open Filter
open scoped BigOperators Matrix
namespace CPhysRealZeroFixedMultiplierExhaustion184
open KWCPhys363
open CPhysOutputCurrentIdentification144

theorem cast_current (A : Mat24) (r : R24) :
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (r i : ℂ) * (A i j : ℂ) * (r j : ℂ)).re =
      ∑ i : Fin 24, r i * (A.mulVec r) i := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.mul_re, mul_assoc]

theorem real_K_current_limit (g : P0) (hg : D0r g) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
    let R : ℝ → Mat24 := fun u =>
      B u * (G + (a u) • L) + (M u).transpose * V0 u - (1 / 2 : ℝ) • 1;
    let K : ℝ → Mat24 := fun u => (s u) • (X * R u);
    let r : ℝ → R24 := fun u i => (extend (realInclusion g) u i).re;
    Tendsto (fun u => ∑ i : Fin 24, r u i * ((K u).mulVec (r u)) i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 : ℝ)) := by
  intro B R K r
  have hf := CPhysRealZeroDomainInclusion107.real_zero_domain_to_complex g hg
  have hj := CPhysOutputCurrentIdentification144.matrix_current_pole_limit 0
    (realInclusion g) hf
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hj
  have hk (u : ℝ) :
      (s u : ℂ) • (cx X * cx (R u)) =
        (fun i j => (K u i j : ℂ)) := by
    change (s u : ℂ) • (cx X * cx (R u)) = cx (K u)
    dsimp only [K]
    rw [cx_smul, cx_mul]
  apply hj.congr
  intro u
  change (∑ i : Fin 24, ∑ j : Fin 24, star (extend (realInclusion g) u i) *
    (((s u : ℂ) • (cx X * cx (R u))) i j) * extend (realInclusion g) u j).re = _
  rw [hk u]
  have he : extend (realInclusion g) u = fun i => (r u i : ℂ) :=
    funext (CPhysRealZeroFixedCorrectionPole174.extend_real g u)
  rw [he]
  exact cast_current (K u) (r u)

theorem real_Q_current_limit (g : P0) (hg : D0r g) :
    let r : ℝ → R24 := fun u i => (extend (realInclusion g) u i).re;
    Tendsto (fun u => ∑ i : Fin 24, r u i *
      ((CPhysZeroFixedCorrection169Application.fixedQ u).mulVec (r u)) i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 : ℝ)) := by
  intro r
  have hj := (CPhysRealZeroFixedCorrectionPole174.actual_fixed_Q_current_pole_bound_and_limit
    g hg).2
  change Tendsto (fun u => ∑ i : Fin 24, ∑ j : Fin 24,
    r u i * CPhysZeroFixedCorrection169Application.fixedQ u i j * r u j)
      (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds (0 : ℝ)) at hj
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0 : ℝ) < 1)] at hj
  apply hj.congr
  intro u
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem total_current_split (A Q : Mat24) (r : R24) :
    (∑ i : Fin 24, r i * ((A + Q).mulVec r) i) =
      (∑ i : Fin 24, r i * (A.mulVec r) i) +
      (∑ i : Fin 24, r i * (Q.mulVec r) i) := by
  simp [Matrix.add_mulVec, mul_add, Finset.sum_add_distrib]
end CPhysRealZeroFixedMultiplierExhaustion184
