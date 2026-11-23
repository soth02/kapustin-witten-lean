import CPhysLiteralZeroPotentialCartesian214
import CPhysSignedPotentialDifference155Application
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLiteralSignedPotentialQuadratic223

/-- Conjugate-first ordered double pairing on `Fin 24`. -/
noncomputable def pair (u : C24) (A : Matrix (Fin 24) (Fin 24) ℂ) : ℂ :=
  ∑ i : Fin 24, ∑ j : Fin 24, star (u i) * A i j * u j

theorem pair_add (u : C24) (A E : Matrix (Fin 24) (Fin 24) ℂ) :
    pair u (A + E) = pair u A + pair u E := by
  unfold pair
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem pair_sub (u : C24) (A E : Matrix (Fin 24) (Fin 24) ℂ) :
    pair u (A - E) = pair u A - pair u E := by
  unfold pair
  simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem pair_neg (u : C24) (A : Matrix (Fin 24) (Fin 24) ℂ) :
    pair u (-A) = -pair u A := by
  unfold pair
  simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

theorem pair_smul (u : C24) (c : ℂ) (A : Matrix (Fin 24) (Fin 24) ℂ) :
    pair u (c • A) = c * pair u A := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

theorem pair_one (u : C24) :
    pair u (1 : Matrix (Fin 24) (Fin 24) ℂ) = ∑ i : Fin 24, star (u i) * u i := by
  unfold pair
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Finite Gram identity, conjugate-first order preserved. -/
theorem pair_gram (u w : C24) (A : Matrix (Fin 24) (Fin 24) ℂ)
    (hw : ∀ k : Fin 24, ∑ j : Fin 24, A k j * u j = w k) :
    pair u (A.conjTranspose * A) = ∑ k : Fin 24, star (w k) * w k := by
  unfold pair
  calc ∑ i : Fin 24, ∑ j : Fin 24, star (u i) * (A.conjTranspose * A) i j * u j
      = ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
          star (A k i * u i) * (A k j * u j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply, star_mul']
        ring
    _ = ∑ i : Fin 24, ∑ k : Fin 24, ∑ j : Fin 24,
          star (A k i * u i) * (A k j * u j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin 24, ∑ i : Fin 24, ∑ j : Fin 24,
          star (A k i * u i) * (A k j * u j) := Finset.sum_comm
    _ = ∑ k : Fin 24, star (w k) * w k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hw k, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem re_sum_star_mul_self (w : C24) :
    (∑ k : Fin 24, star (w k) * w k).re = square w := by
  rw [Complex.re_sum]
  unfold square
  exact Finset.sum_congr rfl fun k _ => re_star_mul_self (w k)

theorem literal_signed_potential_quadratic
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (u : C24) :
    let Z : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m v =>
      CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.R v) +
        (Complex.I * (m : ℂ)) • CPhysOutputHermitianSymmetries134.lift
          (CPhysOutputHermitianSymmetries134.B v);
    let K : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m v =>
      (s v : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Z m v);
    let Kp : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
      deriv (fun v : ℝ => K n v i j) h;
    let N : Mat24 := ZPN209.litN h (s h);
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (u i) * (((Z n h).conjTranspose * Z n h - Kp) i j) * u j).re =
      square (fun k => Complex.I * (n : ℂ) * u k +
        mv G u k + (a h : ℂ) * mv L u k) / p h +
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (u i) * (CPhysOutputHermitianSymmetries134.lift N i j) * u j).re /
        (h ^ 2 * (q h) ^ 2) + square u / 4 := by
  intro Z K Kp N
  -- local abbreviations for the two modes
  let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
    CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) +
      (Complex.I * (n : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ)
  let Fn0 : Matrix (Fin 24) (Fin 24) ℂ :=
    CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) +
      (Complex.I * ((0 : ℤ) : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ)
  let Kp0 : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
    deriv (fun v : ℝ => K 0 v i j) h
  -- accepted MDP signed difference
  have hd : ((Z n h).conjTranspose * Z n h - Kp) -
      ((Z 0 h).conjTranspose * Z 0 h - Kp0) =
      -((p h)⁻¹ : ℂ) • (Fn * Fn - Fn0 * Fn0) :=
    CPhysSignedPotentialDifference155Application.literal_signed_potential_difference
      n h hh0 hh1
  have hFn0 : Fn0 = CPhysOutputHermitianSymmetries134.lift
      (CPhysOutputHermitianSymmetries134.F h) := by
    simp only [Fn0, Int.cast_zero, mul_zero, zero_smul, add_zero]
  -- accepted ZPS zero-mode potential on the same current
  have hZ0 : ∀ v : ℝ, Z 0 v = CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.R v) := by
    intro v
    simp only [Z, Int.cast_zero, mul_zero, zero_smul, add_zero]
  have hK0 : Kp0 = CPhysOutputHermitianSymmetries134.lift (CPhysZeroMeridianCurrentClearing175.realDerivative h) := by
    have hc := CPhysLiteralZeroPotentialCartesian214.current_complex_derivative h hh0 hh1
    rw [← hc]
    ext i j
    simp only [Kp0, K, hZ0]
  have hP0 : (Z 0 h).conjTranspose * Z 0 h - Kp0 =
      CPhysOutputHermitianSymmetries134.lift ((-(p h)⁻¹) • (CPhysOutputHermitianSymmetries134.F h *
          CPhysOutputHermitianSymmetries134.F h) + (h ^ 2 * (q h) ^ 2)⁻¹ • N +
        (1 / 4 : ℝ) • (1 : Mat24)) := by
    rw [hK0, hZ0, CPhysOutputHermitianSymmetries134.lift_conjTranspose,
      ← CPhysOutputHermitianSymmetries134.lift_mul,
      ← CPhysOutputHermitianSymmetries134.lift_sub,
      CPhysLiteralZeroPotentialCartesian214.real_zero_potential h hh0 hh1]
  -- skew-Hermitian mode matrix
  have hskew : Fn.conjTranspose = -Fn := by
    simp only [Fn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, CPhysOutputHermitianSymmetries134.mode_star,
      CPhysOutputHermitianSymmetries134.lift_conjTranspose,
      CPhysOutputHermitianSymmetries134.F_skew,
      CPhysOutputHermitianSymmetries134.lift_neg, neg_smul, neg_add]
  have hsq : Fn * Fn = -(Fn.conjTranspose * Fn) := by
    rw [hskew, neg_mul, neg_neg]
  -- action of Fn on u
  have hw : ∀ k : Fin 24, ∑ j : Fin 24, Fn k j * u j =
      Complex.I * (n : ℂ) * u k + mv G u k + (a h : ℂ) * mv L u k := by
    intro k
    simp only [Fn, CPhysOutputHermitianSymmetries134.lift,
      CPhysOutputHermitianSymmetries134.F, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mv, Complex.ofRealHom_eq_coe, Complex.ofReal_add,
      Complex.ofReal_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    rw [mul_assoc]
    ring_nf
  have hgram := pair_gram u _ Fn hw
  -- assemble at the level of the pairing
  have hmat : (Z n h).conjTranspose * Z n h - Kp =
      (((Z n h).conjTranspose * Z n h - Kp) -
        ((Z 0 h).conjTranspose * Z 0 h - Kp0)) +
      ((Z 0 h).conjTranspose * Z 0 h - Kp0) := by abel
  have hpair : pair u ((Z n h).conjTranspose * Z n h - Kp) =
      ((p h)⁻¹ : ℂ) * pair u (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) * pair u (CPhysOutputHermitianSymmetries134.lift N) +
      ((1 / 4 : ℝ) : ℂ) * pair u 1 := by
    rw [hmat, hd, hP0, hsq, hFn0]
    simp only [CPhysOutputHermitianSymmetries134.lift_add,
      CPhysOutputHermitianSymmetries134.lift_smul, pair_neg,
      CPhysOutputHermitianSymmetries134.lift_mul, pair_add, pair_sub, pair_smul,
      Matrix.map_one, CPhysSignedPotentialDifference155.lift_one]
    push_cast
    ring
  show (pair u ((Z n h).conjTranspose * Z n h - Kp)).re = _
  rw [hpair, hgram, pair_one]
  have hpinv : ((p h)⁻¹ : ℂ) = (((p h)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hpinv]
  simp only [Complex.add_re, Complex.re_ofReal_mul, re_sum_star_mul_self]
  show _ = _ / p h + (pair u (CPhysOutputHermitianSymmetries134.lift N)).re /
    (h ^ 2 * (q h) ^ 2) + square u / 4
  ring

end CPhysLiteralSignedPotentialQuadratic223
