import CPhysLiteralOutputSquare140
import CPhysRealification140
import CPhysUnitRealCurrentJet107
import CPhysUnitRealCompletion106
import CPhysDomainInteriorSmooth106

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysUnitPhysicalCompletion151
open KWCPhys363
theorem quad_add (A B : Matrix (Fin 24) (Fin 24) ℂ) (u : C24) :
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * (A + B) i j * u j).re =
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * A i j * u j).re +
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * B i j * u j).re := by
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

theorem quad_sub (A B : Matrix (Fin 24) (Fin 24) ℂ) (u : C24) :
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * (A - B) i j * u j).re =
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * A i j * u j).re -
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * B i j * u j).re := by
  simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

theorem quad_smul_real (r : ℝ) (A : Matrix (Fin 24) (Fin 24) ℂ) (u : C24) :
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * ((r : ℂ) • A) i j * u j).re =
    r * (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * A i j * u j).re := by
  rw [CPhysLiteralOutputSquare140.quad_eq, Matrix.smul_mulVec_assoc,
    dotProduct_smul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    CPhysLiteralOutputSquare140.quad_eq]

theorem quad_one (u : C24) :
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * (1 : Matrix (Fin 24) (Fin 24) ℂ) i j * u j).re =
    square u := by
  rw [CPhysLiteralOutputSquare140.quad_eq, Matrix.one_mulVec,
    ← CPhysLiteralOutputSquare140.square_eq]

theorem actual_mode_one_completed_square
    (g : P) (hg : Dn 1 g)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (S : ℝ → Matrix (Fin 48) (Fin 48) ℝ)
    (Sp : Matrix (Fin 48) (Fin 48) ℝ)
    (hS : ∀ i j : Fin 48, HasDerivAt (fun t => S t i j) (Sp i j) h)
    (hsym : (S h).transpose = S h) :
    let α : ℝ := 556 / 557
    let δ : ℝ := 1 / 557
    let c : ℝ := α * p h
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1
    let Q : Matrix (Fin 24) (Fin 24) ℂ :=
      (((1 / 4 + 1 / h ^ 2 : ℝ) : ℂ)) • 1 +
        (((p h)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (s t : ℂ) • (Xc * Z t)
    let Kp : Matrix (Fin 24) (Fin 24) ℂ :=
      fun i j => deriv (fun t => K t i j) h
    let Pm : Matrix (Fin 24) (Fin 24) ℂ :=
      (Z h).conjTranspose * Z h - Kp - (δ : ℂ) • Q
    let Ar : Matrix (Fin 48) (Fin 48) ℝ := fun i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (Pm r q).re)
          (fun q : Fin 24 => -(Pm r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (Pm r q).im)
          (fun q : Fin 24 => (Pm r q).re) j) i
    let H : Matrix (Fin 48) (Fin 48) ℝ := Ar - c⁻¹ • (S h * S h) + Sp
    let x : ℝ → Fin 48 → ℝ := fun t i =>
      Fin.addCases (fun k : Fin 24 => (extend g t k).re)
        (fun k : Fin 24 => (extend g t k).im) i
    let d : Fin 48 → ℝ := fun i =>
      Fin.addCases (fun k : Fin 24 => (heightDeriv g h k).re)
        (fun k : Fin 24 => (heightDeriv g h k).im) i
    let JH : ℝ → ℝ := fun t =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g t i) * K t i j * extend g t j).re
    let JS : ℝ → ℝ := fun t =>
      ∑ i : Fin 48, x t i * ((S t).mulVec (x t)) i
    square (Tn 1 g h - (1 / 2 : ℂ) • extend g h) -
        δ * AnDensity 1 g h =
      c * (∑ i : Fin 48, (d i + c⁻¹ * ((S h).mulVec (x h)) i) ^ 2) +
        (∑ i : Fin 48, x h i * (H.mulVec (x h)) i) +
        deriv (fun t => JH t - JS t) h := by
  intro α δ c B R Z Xc Gc F Q K Kp Pm Ar H x d JH JS
  have hp : 0 < p h := by unfold p; nlinarith
  have hc : 0 < c := mul_pos (by norm_num : (0 : ℝ) < 556 / 557) hp
  have hd0 : DifferentiableAt ℝ (extend g) h :=
    ((CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior 1 g hg).contDiffAt
      (Ioo_mem_nhds hh0 hh1)).differentiableAt (by exact_mod_cast le_top)
  have he : ∀ i, HasDerivAt (fun t => extend g t i) (heightDeriv g h i) h :=
    fun i => (differentiableAt_pi.1 hd0 i).hasDerivAt
  have hx : ∀ i, HasDerivAt (fun t => x t i) (d i) h := by
    intro i
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ i
    · intro k
      simpa only [x, d, Fin.addCases_left, Function.comp_def, Complex.reCLM_apply]
        using Complex.reCLM.hasFDerivAt.comp_hasDerivAt h (he k)
    · intro k
      simpa only [x, d, Fin.addCases_right, Function.comp_def, Complex.imCLM_apply]
        using Complex.imCLM.hasFDerivAt.comp_hasDerivAt h (he k)
  have hJS := CPhysUnitRealCurrentJet107.real48_quadratic_current_hasDerivAt
    x S d Sp h hx hS hsym
  have hJH := CPhysLiteralCurrentDerivative140.literal_current_hasDerivAt 1 g hg h hh0 hh1
  have hJHd : DifferentiableAt ℝ JH h := by
    simpa only [Int.cast_one, mul_one] using hJH.differentiableAt
  have hdiff : deriv (fun t => JH t - JS t) h = deriv JH h - deriv JS h :=
    deriv_sub hJHd hJS.differentiableAt
  have hout := CPhysLiteralOutputSquare140.literal_output_square 1 g hg h hh0 hh1
  have hout' : square (Tn 1 g h - (1 / 2 : ℂ) • extend g h) =
      p h * square (heightDeriv g h) +
        (∑ i : Fin 24, ∑ j : Fin 24,
          star (extend g h i) * ((Z h).conjTranspose * Z h - Kp) i j * extend g h j).re +
        deriv JH h := by
    simpa only [Int.cast_one, mul_one] using hout
  have hang : angular 1 g h = F.mulVec (extend g h) := by
    have ha : angular 1 g h = Complex.I • extend g h + mv G (extend g h) := by
      funext k
      simp [angular]
    rw [ha]
    rw [show F = CPhysOutputHermitianSymmetries134.lift G + Complex.I • 1 from rfl,
      Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      CPhysLiteralOutputSquare140.mv_eq_mulVec]
    exact add_comm _ _
  have hAn : AnDensity 1 g h = p h * square (heightDeriv g h) +
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * Q i j * extend g h j).re := by
    rw [AnDensity, hang, CPhysLiteralOutputSquare140.square_mulVec]
    rw [quad_add, quad_smul_real, quad_smul_real, quad_one,
      CPhysLiteralOutputSquare140.quad_eq]
    simp only [div_eq_mul_inv]
    ring
  have hquad : (∑ i : Fin 24, ∑ j : Fin 24,
      star (extend g h i) * Pm i j * extend g h j).re =
        ∑ i : Fin 48, x h i * (Ar.mulVec (x h)) i := by
    have hr := CPhysRealification140.quadratic_realification Pm (extend g h)
    change _ = ∑ i : Fin 48, x h i * (Ar.mulVec (x h)) i
    rw [hr]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hPm : (∑ i : Fin 24, ∑ j : Fin 24,
      star (extend g h i) * Pm i j * extend g h j).re =
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * ((Z h).conjTranspose * Z h - Kp) i j * extend g h j).re -
      δ * (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * Q i j * extend g h j).re := by
    exact (quad_sub _ _ _).trans (by rw [quad_smul_real])
  have hsq : square (heightDeriv g h) = ∑ i : Fin 48, (d i)^2 :=
    CPhysRealification140.square_realification _
  have hcomp := CPhysUnitRealCompletion106.real48_completion_identity c hc (S h) Sp hsym (x h) d
  have hH : H = Ar + (Sp - c⁻¹ • (S h * S h)) := by dsimp [H]; module
  have hHq : (∑ i : Fin 48, x h i * (H.mulVec (x h)) i) =
      (∑ i : Fin 48, x h i * (Ar.mulVec (x h)) i) +
      ∑ i : Fin 48, x h i * ((Sp - c⁻¹ • (S h * S h)).mulVec (x h)) i := by
    rw [hH, Matrix.add_mulVec]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hdiff, hJS.deriv, hHq]
  rw [hout', hAn]
  rw [← hquad, hPm, hsq]
  have hac : c = (1 - δ) * p h := by dsimp [c, α, δ]; ring
  rw [hac] at hcomp
  rw [hac]
  linear_combination -hcomp

end CPhysUnitPhysicalCompletion151