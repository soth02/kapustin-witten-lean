import CPhysLiteralOutputSquare140
import CPhysRiccatiCurrentDerivative145

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysRiccatiCompletion145
open KWCPhys363

theorem square_affine (d u v : C24) (a b : ℝ) :
    square (d - ((a : ℂ) • u - (b : ℂ) • v)) =
      square d + a ^ 2 * square u + b ^ 2 * square v -
        2 * a * (star d ⬝ᵥ u).re + 2 * b * (star d ⬝ᵥ v).re -
        2 * a * b * (star u ⬝ᵥ v).re := by
  have he (k : Fin 24) :
      ‖(d - ((a : ℂ) • u - (b : ℂ) • v)) k‖ ^ 2 =
      ‖d k‖ ^ 2 + a ^ 2 * ‖u k‖ ^ 2 + b ^ 2 * ‖v k‖ ^ 2 -
        2 * a * (star (d k) * u k).re +
        2 * b * (star (d k) * v k).re -
        2 * a * b * (star (u k) * v k).re := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  simp only [square, he, dotProduct, Pi.star_apply, Complex.re_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem scalar_cancellation (h : ℝ) (hh : h ≠ 0) :
    p h * (1 / (2 * h)) ^ 2 + (1 / (4 * h ^ 2) + 3 / 4) -
      (1 / (2 * h ^ 2) + 1 / 2) = 0 := by
  unfold p
  field_simp
  <;> ring

theorem mode_hermitian (n : ℤ) :
    (((n : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
      Complex.I • (show Matrix (Fin 24) (Fin 24) ℂ from fun i j => (G i j : ℂ))).conjTranspose) =
    (n : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
      Complex.I • (show Matrix (Fin 24) (Fin 24) ℂ from fun i j => (G i j : ℂ)) := by
  have hG (i j : Fin 24) : (G j i : ℂ) = -(G i j : ℂ) := by
    have he := congrArg (fun A : Mat24 => A i j) KWCPhysFrame007.G_skew
    simpa using congrArg (fun r : ℝ => (r : ℂ)) he
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  rw [hG]
  by_cases hij : i = j
  · subst j; simp [Complex.star_def] <;> ring
  · simp [hij, Ne.symm hij, Complex.star_def] <;> ring

theorem completion_algebra (h : ℝ) (hh : h ≠ 0) (hp : p h ≠ 0)
    (d u w : C24) :
    p h * square d =
      p h * square (d - (((1 / (2 * h) : ℝ) : ℂ) • u -
        ((h / p h : ℝ) : ℂ) • w)) +
      (1 / (4 * h ^ 2) + 3 / 4) * square u +
      2 * (star u ⬝ᵥ w).re - h ^ 2 / p h * square w +
      (2 * (p h / (2 * h) * (star d ⬝ᵥ u).re - h * (star d ⬝ᵥ w).re) -
        (1 / (2 * h ^ 2) + 1 / 2) * square u - (star u ⬝ᵥ w).re) := by
  rw [square_affine]
  unfold p at hp ⊢
  field_simp [hh, hp]
  <;> ring

set_option maxHeartbeats 800000 in
theorem literal_riccati_completion
    (n : ℤ) (g : P) (hg : Dn n g)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u)
    let J : ℝ → ℝ := fun u =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g u i) * K u i j * extend g u j).re
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (n : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • Gc
    let mg : ℝ → C24 := fun u =>
      (n : ℂ) • extend g u - Complex.I • mv G (extend g u)
    let JR : ℝ → ℝ := fun u =>
      (p u / (2 * u)) * square (extend g u) -
        u * (∑ k : Fin 24, star (extend g u k) * mg u k).re
    let Kp : Matrix (Fin 24) (Fin 24) ℂ :=
      fun i j => deriv (fun u : ℝ => K u i j) h
    let Residual : Matrix (Fin 24) (Fin 24) ℂ :=
      (Z h).conjTranspose * Z h - Kp +
        ((1 / (4 * h ^ 2) + 3 / 4 : ℝ) : ℂ) • 1 +
        (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)
    square (Tn n g h - (1 / 2 : ℂ) • extend g h) =
      p h * square
        (heightDeriv g h -
          (((1 / (2 * h) : ℝ) : ℂ) • extend g h -
            ((h / p h : ℝ) : ℂ) • mg h)) +
        (∑ i : Fin 24, ∑ j : Fin 24,
          star (extend g h i) * Residual i j * extend g h j).re +
        deriv (fun u : ℝ => J u + JR u) h := by
  intro B R Z Xc K J Gc Mn mg JR Kp Residual
  have hsqi : square (Tn n g h - (1 / 2 : ℂ) • extend g h) =
      p h * square (heightDeriv g h) +
      (∑ i : Fin 24, ∑ j : Fin 24, star (extend g h i) *
        ((Z h).conjTranspose * Z h - Kp) i j * extend g h j).re + deriv J h :=
    CPhysLiteralOutputSquare140.literal_output_square n g hg h hh0 hh1
  have hj : DifferentiableAt ℝ J h :=
    (CPhysLiteralCurrentDerivative140.literal_current_hasDerivAt n g hg h hh0 hh1).differentiableAt
  have hr : HasDerivAt JR
      (2 * (∑ k : Fin 24, star (heightDeriv g h k) *
        (((p h / (2 * h) : ℝ) : ℂ) * extend g h k - (h : ℂ) * mg h k)).re +
      (∑ k : Fin 24, star (extend g h k) *
        (((-(1 / (2 * h ^ 2) + 1 / 2) : ℝ) : ℂ) * extend g h k - mg h k)).re) h :=
    CPhysRiccatiCurrentDerivative145.riccati_current_hasDerivAt n g hg h hh0 hh1
  let u := extend g h
  let d := heightDeriv g h
  let w := mg h
  have hmg : w = Mn *ᵥ u := by
    change (n : ℂ) • u - Complex.I • mv G u = _
    simp only [Mn, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
    rw [CPhysLiteralOutputSquare140.mv_eq_mulVec]
    rfl
  have hMH : Mn.conjTranspose = Mn := mode_hermitian n
  have hm2 : (star u ⬝ᵥ ((Mn * Mn) *ᵥ u)).re = square w := by
    rw [hmg, CPhysLiteralOutputSquare140.square_mulVec, hMH]
  have hres :
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (u i) * Residual i j * u j).re =
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (u i) * ((Z h).conjTranspose * Z h - Kp) i j * u j).re +
      (1 / (4 * h ^ 2) + 3 / 4) * square u +
      2 * (star u ⬝ᵥ w).re - h ^ 2 / p h * square w := by
    rw [CPhysLiteralOutputSquare140.quad_eq, CPhysLiteralOutputSquare140.quad_eq]
    simp only [Residual, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← CPhysLiteralOutputSquare140.square_eq, ← hmg, hm2]
    norm_num
  have hrd : deriv JR h =
      2 * (p h / (2 * h) * (star d ⬝ᵥ u).re -
        h * (star d ⬝ᵥ w).re) -
      (1 / (2 * h ^ 2) + 1 / 2) * square u - (star u ⬝ᵥ w).re := by
    have ht := hr.deriv
    rw [CPhysRiccatiCurrentDerivative145.pair_affine] at ht
    have hb := CPhysRiccatiCurrentDerivative145.pair_affine u u w
      (-(1 / (2 * h ^ 2) + 1 / 2)) 1
    simp only [Complex.ofReal_one, one_mul] at hb
    rw [hb, ← CPhysRiccatiCurrentDerivative145.square_pair] at ht
    change deriv JR h = _ at ht
    simpa only [dotProduct, Pi.star_apply, neg_mul, sub_eq_add_neg, add_assoc] using ht
  have hsum : deriv (fun x : ℝ => J x + JR x) h = deriv J h + deriv JR h :=
    deriv_add hj hr.differentiableAt
  have hp : p h ≠ 0 := by unfold p; nlinarith
  have hh : h ≠ 0 := ne_of_gt hh0
  rw [hsqi, hres, hsum, hrd]
  have hc := completion_algebra h hh hp d u w
  linarith
end CPhysRiccatiCompletion145
