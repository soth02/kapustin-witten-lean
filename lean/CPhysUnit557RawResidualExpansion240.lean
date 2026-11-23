import CPhysLiteralSignedPotentialQuadratic223
import CPhysUnitCorrectionPoleLimit159
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557RawResidualExpansion240

/-! Helper lemmas about the realification `rho`, stated for any function that
agrees entrywise with the statement's `rho` let (no new data definition). -/

theorem rho_mul_gen
    (rho : Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i)
    (A E : Matrix (Fin 24) (Fin 24) ℂ) :
    rho (A * E) = rho A * rho E := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases with
  | left r =>
    induction j using Fin.addCases with
    | left c =>
      simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.mul_apply,
        Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib, neg_mul,
        Finset.sum_neg_distrib]
      ring
    | right c =>
      simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.mul_apply,
        Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib, neg_mul, mul_neg,
        Finset.sum_neg_distrib, neg_add]
  | right r =>
    induction j using Fin.addCases with
    | left c =>
      simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.mul_apply,
        Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
      ring
    | right c =>
      simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.mul_apply,
        Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib, neg_mul, mul_neg,
        Finset.sum_neg_distrib]
      ring

theorem rho_add_gen
    (rho : Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i)
    (A E : Matrix (Fin 24) (Fin 24) ℂ) :
    rho (A + E) = rho A + rho E := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.add_apply,
      Complex.add_re, Complex.add_im, neg_add]

theorem rho_smul_gen
    (rho : Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i)
    (c : ℝ) (A : Matrix (Fin 24) (Fin 24) ℂ) :
    rho ((c : ℂ) • A) = c • rho A := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_neg]

theorem rho_one_gen
    (rho : Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i) :
    rho 1 = 1 := by
  ext i j
  induction i using Fin.addCases with
  | left r =>
    induction j using Fin.addCases with
    | left c =>
      simp only [hrho, Fin.addCases_left, Matrix.one_apply, Fin.castAdd_inj]
      split_ifs <;> simp
    | right c =>
      simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.one_apply]
      have hne : Fin.castAdd 24 r ≠ Fin.natAdd 24 c := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      split_ifs <;> simp_all
  | right r =>
    induction j using Fin.addCases with
    | left c =>
      simp only [hrho, Fin.addCases_left, Fin.addCases_right, Matrix.one_apply]
      have hne : Fin.natAdd 24 r ≠ Fin.castAdd 24 c := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      split_ifs <;> simp_all
    | right c =>
      simp only [hrho, Fin.addCases_right, Matrix.one_apply, Fin.natAdd_inj]
      split_ifs <;> simp

theorem rho_Mc_gen
    (rho : Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i) :
    rho (1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) =
      CPhysUnitLambda145.ModeM := by
  ext i j
  induction i using Fin.addCases with
  | left r =>
    induction j using Fin.addCases with
    | left c =>
      simp only [hrho, CPhysUnitLambda145.ModeM, Fin.addCases_left, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, CPhysOutputHermitianSymmetries134.lift,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.sub_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      split_ifs <;> simp
    | right c =>
      simp only [hrho, CPhysUnitLambda145.ModeM, Fin.addCases_left, Fin.addCases_right,
        Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, CPhysOutputHermitianSymmetries134.lift,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.sub_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      split_ifs <;> simp
  | right r =>
    induction j using Fin.addCases with
    | left c =>
      simp only [hrho, CPhysUnitLambda145.ModeM, Fin.addCases_left, Fin.addCases_right,
        Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, CPhysOutputHermitianSymmetries134.lift,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.sub_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      split_ifs <;> simp
    | right c =>
      simp only [hrho, CPhysUnitLambda145.ModeM, Fin.addCases_right, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, CPhysOutputHermitianSymmetries134.lift,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.sub_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      split_ifs <;> simp

/-- `G` and `L` commute (mixed-product rule for the literal `kr`). -/
theorem G_L_commute : G * L = L * G := by
  have hA := CPhysUnitLambda145.A_L_commute
  simp only [Commute, SemiconjBy, CPhysUnitLambda145.A] at hA
  show (kr j 1 + L) * L = L * (kr j 1 + L)
  rw [add_mul, mul_add, hA]

/-- Complex 24×24 algebra of the mode-one potential (literal generators, `G L = L G`). -/
theorem pm_alg (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (α δ : ℝ) (hα : α = 1 - δ) :
    -((p h)⁻¹ : ℂ) •
        ((CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) +
            Complex.I • 1) *
          (CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) +
            Complex.I • 1) -
          CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) *
          CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h)) +
      CPhysOutputHermitianSymmetries134.lift ((-(p h)⁻¹) •
        (CPhysOutputHermitianSymmetries134.F h *
          CPhysOutputHermitianSymmetries134.F h) +
        (h ^ 2 * (q h) ^ 2)⁻¹ • ZPN209.litN h (s h) +
        (1 / 4 : ℝ) • (1 : Mat24)) -
      (δ : ℂ) • ((((1 / 4 + 1 / h ^ 2 : ℝ)) : ℂ) • 1 +
        (((p h)⁻¹ : ℝ) : ℂ) •
          ((-CPhysOutputHermitianSymmetries134.lift G - Complex.I • 1) *
            (CPhysOutputHermitianSymmetries134.lift G + Complex.I • 1))) =
    ((α / p h : ℝ) : ℂ) •
        ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) *
          (1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G)) +
      ((4 * Complex.I / (q h : ℂ)) •
        ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) *
          CPhysOutputHermitianSymmetries134.lift L) -
        (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
          (CPhysOutputHermitianSymmetries134.lift L *
            CPhysOutputHermitianSymmetries134.lift L)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((α / 4 - δ / h ^ 2 : ℝ) : ℂ) • 1 := by
  have hp : p h ≠ 0 := by unfold p; nlinarith
  have hq : q h ≠ 0 := by unfold q; positivity
  have hh : h ≠ 0 := ne_of_gt hh0
  have hpC : (p h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hqC : (q h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hFlift : CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) =
      CPhysOutputHermitianSymmetries134.lift G +
        (a h : ℂ) • CPhysOutputHermitianSymmetries134.lift L := by
    simp only [CPhysOutputHermitianSymmetries134.F, CPhysOutputHermitianSymmetries134.lift_add,
      CPhysOutputHermitianSymmetries134.lift_smul]
  have hgl : CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift G =
      CPhysOutputHermitianSymmetries134.lift G * CPhysOutputHermitianSymmetries134.lift L := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul, ← CPhysOutputHermitianSymmetries134.lift_mul,
      G_L_commute]
  subst hα
  simp only [CPhysOutputHermitianSymmetries134.lift_add,
    CPhysOutputHermitianSymmetries134.lift_smul,
    CPhysOutputHermitianSymmetries134.lift_mul,
    CPhysSignedPotentialDifference155.lift_one, hFlift]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_sub, smul_neg, neg_mul, mul_neg, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hgl, neg_add, neg_sub, neg_neg, Complex.I_mul_I]
  match_scalars <;> (try simp only [a]) <;> (try push_cast) <;> (try field_simp) <;> (try ring_nf) <;>
    (try simp only [Complex.I_sq]) <;> (try ring_nf) <;> (try field_simp) <;> ring
  all_goals
    have key : ∀ P H D : ℂ, P ≠ 0 → H ≠ 0 →
        P ^ 3 * H ^ 4 - P ^ 8 * H ^ 12 * D * P⁻¹ ^ 6 * H⁻¹ ^ 8 * 4 +
            P ^ 8 * H ^ 12 * P⁻¹ ^ 6 * H⁻¹ ^ 8 * 4 +
          (-(P ^ 9 * H ^ 10 * D * P⁻¹ ^ 6 * H⁻¹ ^ 8 * 4) -
            P ^ 9 * H ^ 12 * D * P⁻¹ ^ 6 * H⁻¹ ^ 8) =
        P ^ 2 * H ^ 4 * 4 + (-(P ^ 2 * H ^ 4 * D * 4) - P ^ 3 * H ^ 2 * D * 4) +
          (P ^ 3 * H ^ 4 - P ^ 3 * H ^ 4 * D) := by
      intro P H D hP hH
      have e1 : P ^ 8 * P⁻¹ ^ 6 = P ^ 2 := by
        rw [inv_pow, show (8:ℕ) = 2 + 6 from rfl, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 6 hP), mul_one]
      have e2 : P ^ 9 * P⁻¹ ^ 6 = P ^ 3 := by
        rw [inv_pow, show (9:ℕ) = 3 + 6 from rfl, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 6 hP), mul_one]
      have e3 : H ^ 12 * H⁻¹ ^ 8 = H ^ 4 := by
        rw [inv_pow, show (12:ℕ) = 4 + 8 from rfl, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 8 hH), mul_one]
      have e4 : H ^ 10 * H⁻¹ ^ 8 = H ^ 2 := by
        rw [inv_pow, show (10:ℕ) = 2 + 8 from rfl, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 8 hH), mul_one]
      linear_combination (-4 * H ^ 12 * D * H⁻¹ ^ 8 + 4 * H ^ 12 * H⁻¹ ^ 8) * e1
        + (-4 * H ^ 10 * D * H⁻¹ ^ 8 - H ^ 12 * D * H⁻¹ ^ 8) * e2
        + (-4 * P ^ 2 * D + 4 * P ^ 2 - P ^ 3 * D) * e3 + (-4 * P ^ 3 * D) * e4
    exact key _ _ _ hpC hhC

/-- Real 48×48 assembly of the ordered square; `Λ Corr` and `Corr Λ` kept apart. -/
theorem real_assembly
    (Λ Corr Corrp MM Wr Nr : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (h α δ c : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (hα : α ≠ 0) (hΛ2 : Λ * Λ = MM) :
    (α / p h) • MM + Wr + c • Nr + (α / 4 - δ / h ^ 2) • 1 -
        (α * p h)⁻¹ •
          ((α • (h • Λ - (p h / (2 * h)) • 1) + (h * p h) • Corr) *
            (α • (h • Λ - (p h / (2 * h)) • 1) + (h * p h) • Corr)) +
        (α • (Λ + (1 / (2 * h ^ 2) + 1 / 2) • 1) +
          (1 - 3 * h ^ 2) • Corr + (h * p h) • Corrp) =
      c • Nr + α • (MM + (2 : ℝ) • Λ + 1) + ((α / 4 - δ) / h ^ 2) • 1 + Wr +
        (2 - 4 * h ^ 2) • Corr + (h * p h) • Corrp -
        (h ^ 2) • (Λ * Corr + Corr * Λ) -
        (h ^ 2 * p h / α) • (Corr * Corr) := by
  have hh : h ≠ 0 := ne_of_gt hh0
  have hpr : 1 - h ^ 2 ≠ 0 := by nlinarith
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_sub, smul_neg, neg_mul, mul_neg, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hΛ2, neg_add, neg_sub, neg_neg]
  match_scalars <;> (try simp only [p]) <;> (try field_simp) <;> ring

theorem literal_raw_unit557_residual_expansion
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    let Mc : Matrix (Fin 24) (Fin 24) ℂ := 1 - Complex.I • Gc;
    H h =
      (h ^ 2 * (q h) ^ 2)⁻¹ •
        rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) +
      α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
        (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) / h ^ 2) • 1 +
      rho ((4 * Complex.I / (q h : ℂ)) •
        (Mc * CPhysOutputHermitianSymmetries134.lift L) -
        (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
          (CPhysOutputHermitianSymmetries134.lift L *
            CPhysOutputHermitianSymmetries134.lift L)) +
      (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
      (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
      (h ^ 2 * p h / α) • (Corr h * Corr h) := by
  intro α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H Mc
  have hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i := fun _ _ _ => rfl
  have rmul := rho_mul_gen rho hrho
  have radd := rho_add_gen rho hrho
  have rsmul := rho_smul_gen rho hrho
  have rone := rho_one_gen rho hrho
  have rMc : rho Mc = CPhysUnitLambda145.ModeM := rho_Mc_gen rho hrho
  -- supplier objects (SPQ/MDP spelling, mode n = 1 and n = 0)
  let Zs : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m v =>
    CPhysOutputHermitianSymmetries134.lift
      (CPhysOutputHermitianSymmetries134.R v) +
      (Complex.I * (m : ℂ)) • CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.B v)
  let Ks : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m v =>
    (s v : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Zs m v)
  let Kp1 : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
    deriv (fun v : ℝ => Ks 1 v i j) h
  let Kp0 : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
    deriv (fun v : ℝ => Ks 0 v i j) h
  let Fn1 : Matrix (Fin 24) (Fin 24) ℂ :=
    CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) +
      (Complex.I * ((1 : ℤ) : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ)
  let Fn0 : Matrix (Fin 24) (Fin 24) ℂ :=
    CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.F h) +
      (Complex.I * ((0 : ℤ) : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ)
  have hd : ((Zs 1 h).conjTranspose * Zs 1 h - Kp1) -
      ((Zs 0 h).conjTranspose * Zs 0 h - Kp0) =
      -((p h)⁻¹ : ℂ) • (Fn1 * Fn1 - Fn0 * Fn0) :=
    CPhysSignedPotentialDifference155Application.literal_signed_potential_difference
      1 h hh0 hh1
  have hFn0 : Fn0 = CPhysOutputHermitianSymmetries134.lift
      (CPhysOutputHermitianSymmetries134.F h) := by
    simp only [Fn0, Int.cast_zero, mul_zero, zero_smul, add_zero]
  have hFn1 : Fn1 = CPhysOutputHermitianSymmetries134.lift
      (CPhysOutputHermitianSymmetries134.F h) + Complex.I • 1 := by
    simp only [Fn1, Int.cast_one, mul_one]
  have hZ0 : ∀ v : ℝ, Zs 0 v =
      CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.R v) := by
    intro v
    simp only [Zs, Int.cast_zero, mul_zero, zero_smul, add_zero]
  have hK0 : Kp0 = CPhysOutputHermitianSymmetries134.lift
      (CPhysZeroMeridianCurrentClearing175.realDerivative h) := by
    have hc := CPhysLiteralZeroPotentialCartesian214.current_complex_derivative h hh0 hh1
    rw [← hc]
    ext i j
    simp only [Kp0, Ks, hZ0]
  have hP0 : (Zs 0 h).conjTranspose * Zs 0 h - Kp0 =
      CPhysOutputHermitianSymmetries134.lift ((-(p h)⁻¹) •
        (CPhysOutputHermitianSymmetries134.F h *
          CPhysOutputHermitianSymmetries134.F h) +
        (h ^ 2 * (q h) ^ 2)⁻¹ • ZPN209.litN h (s h) +
        (1 / 4 : ℝ) • (1 : Mat24)) := by
    rw [hK0, hZ0, CPhysOutputHermitianSymmetries134.lift_conjTranspose,
      ← CPhysOutputHermitianSymmetries134.lift_mul,
      ← CPhysOutputHermitianSymmetries134.lift_sub,
      CPhysLiteralZeroPotentialCartesian214.real_zero_potential h hh0 hh1]
  -- identification of the statement's telescope with the supplier spelling
  have hZ : ∀ v : ℝ, Z v = Zs 1 v := by
    intro v
    ext i j
    simp only [Zs, Int.cast_one, mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hK : K = Ks 1 := by
    funext v
    show (s v : ℂ) • (Xc * Z v) =
      (s v : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Zs 1 v)
    rw [hZ v]
    rfl
  have hKp : Kp h = Kp1 := by
    show (fun i j => deriv (fun v => K v i j) h) = Kp1
    rw [hK]
  have hmat : (Z h).conjTranspose * Z h - Kp h =
      -((p h)⁻¹ : ℂ) • (Fn1 * Fn1 - Fn0 * Fn0) +
      CPhysOutputHermitianSymmetries134.lift ((-(p h)⁻¹) •
        (CPhysOutputHermitianSymmetries134.F h *
          CPhysOutputHermitianSymmetries134.F h) +
        (h ^ 2 * (q h) ^ 2)⁻¹ • ZPN209.litN h (s h) +
        (1 / 4 : ℝ) • (1 : Mat24)) := by
    rw [hZ h, hKp, ← hP0, ← hd]
    abel
  -- complex algebra with the literal generators
  have hF : F = CPhysOutputHermitianSymmetries134.lift G + Complex.I • 1 := rfl
  have hMc : Mc = 1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G := rfl
  have hFc : F.conjTranspose = -CPhysOutputHermitianSymmetries134.lift G - Complex.I • 1 := by
    rw [hF, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      CPhysOutputHermitianSymmetries134.lift_conjTranspose, KWCPhysFrame007.G_skew,
      CPhysOutputHermitianSymmetries134.lift_neg, Complex.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  have hPm : Pm h = ((α / p h : ℝ) : ℂ) • (Mc * Mc) +
      ((4 * Complex.I / (q h : ℂ)) •
        (Mc * CPhysOutputHermitianSymmetries134.lift L) -
        (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
          (CPhysOutputHermitianSymmetries134.lift L *
            CPhysOutputHermitianSymmetries134.lift L)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((α / 4 - δ / h ^ 2 : ℝ) : ℂ) • 1 := by
    show (Z h).conjTranspose * Z h - Kp h - (δ : ℂ) •
      ((((1 / 4 + 1 / h ^ 2 : ℝ)) : ℂ) • 1 +
        (((p h)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F)) = _
    rw [hmat, hFn1, hFn0, hFc, hF, hMc]
    exact pm_alg h hh0 hh1 α δ (by simp only [α, δ]; norm_num)
  -- real assembly
  have hΛ2 : Λ * Λ = CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM :=
    CPhysUnitLambda145.Lambda_square
  show rho (Pm h) - (α * p h)⁻¹ • (S h * S h) + Sp h = _
  rw [hPm]
  simp only [radd, rsmul, rmul, rMc, rone]
  exact real_assembly Λ (Corr h) (Corrp h) _ _ _ h α δ _ hh0 hh1
    (by simp only [α]; norm_num) hΛ2

end CPhysUnit557RawResidualExpansion240
