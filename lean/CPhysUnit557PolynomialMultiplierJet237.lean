import CPhysUnitCorrectionPoleLimit159
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557PolynomialMultiplierJet237

theorem shifted_power_hasDerivAt (n : ℕ) (h : ℝ) :
    HasDerivAt (fun t : ℝ => (2 * t - 1)^n)
      (2 * (n : ℝ) * (2 * h - 1)^(n - 1)) h := by
  have hs : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 h := by
    simpa using ((hasDerivAt_id h).const_mul 2).sub_const 1
  convert hs.pow n using 1 <;> ring

theorem p_hasDerivAt (h : ℝ) :
    HasDerivAt p (-2 * h) h := by
  unfold p
  convert (hasDerivAt_const h (1 : ℝ)).sub ((hasDerivAt_id h).pow 2) using 1 <;>
    simp only [id_eq] <;> ring

theorem hp_hasDerivAt (h : ℝ) :
    HasDerivAt (fun t : ℝ => t * p t) (1 - 3 * h^2) h := by
  convert (hasDerivAt_id h).mul (p_hasDerivAt h) using 1 <;>
    simp only [id_eq, p] <;> ring

theorem negative_quotient_hasDerivAt (h : ℝ) (hh : h ≠ 0) :
    HasDerivAt (fun t : ℝ => -(p t / (2 * t)))
      (1 / (2 * h^2) + 1 / 2) h := by
  have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 h := by
    simpa using (hasDerivAt_id h).const_mul 2
  convert ((p_hasDerivAt h).div hd (mul_ne_zero (by norm_num) hh)).neg using 1
  unfold p
  field_simp
  <;> ring

theorem correction_entry_hasDerivAt
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (h : ℝ) (i k : Fin (24 + 24)) :
    HasDerivAt (fun t => (∑ j : Fin 8, ((2 * t - 1)^j.val) • Cj j) i k)
      ((∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * h - 1)^(j.val - 1)) • Cj j) i k) h := by
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    HasDerivAt.sum (u := Finset.univ)
      (fun j _ => (shifted_power_hasDerivAt j.val h).mul_const (Cj j i k))

theorem polynomial_multiplier_symmetric_hasDerivAt
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hSym : ∀ j : Fin 8, (Cj j).transpose = Cj j)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let α : ℝ := 556 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      fun t => ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * h - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      α • (Λ + (1 / (2 * h ^ 2) + 1 / 2) • 1) +
      (1 - 3 * h ^ 2) • Corr h + (h * p h) • Corrp;
    (S h).transpose = S h ∧
      ∀ i j : Fin (24 + 24),
        HasDerivAt (fun t => S t i j) (Sp i j) h := by
  dsimp only
  constructor
  · simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_sum, hSym, CPhysUnitLambda145.Lambda_symmetric]
  · intro i k
    have hq := negative_quotient_hasDerivAt h (ne_of_gt hh0)
    have hc := correction_entry_hasDerivAt Cj h i k
    have hb := (((hasDerivAt_id h).mul_const
      ((CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) i k)).add
      (hq.mul_const ((1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) i k))).const_mul
        (556 / 557 : ℝ)
    convert hb.add ((hp_hasDerivAt h).mul hc) using 1 <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.neg_apply, neg_mul, sub_eq_add_neg, id_eq] <;> ring

end CPhysUnit557PolynomialMultiplierJet237
