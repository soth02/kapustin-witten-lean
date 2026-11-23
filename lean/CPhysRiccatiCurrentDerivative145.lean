import CPhysRiccatiCurrentPole141
import CPhysDomainInteriorSmooth106
import CPhysFrame007
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysRiccatiCurrentDerivative145
open KWCPhys363

theorem star_hasDerivAt {f : ℝ → ℂ} {d : ℂ} {h : ℝ}
    (hf : HasDerivAt f d h) : HasDerivAt (fun x => star (f x)) (star d) h := by
  simpa [Complex.star_def] using
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt h hf

theorem re_hasDerivAt {f : ℝ → ℂ} {d : ℂ} {h : ℝ}
    (hf : HasDerivAt f d h) : HasDerivAt (fun x => (f x).re) d.re h := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt h hf

theorem square_pair (v : C24) :
    square v = (∑ k : Fin 24, star (v k) * v k).re := by
  simp only [square, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem pair_re_swap (u v : C24) :
    (∑ k : Fin 24, star (u k) * v k).re =
      (∑ k : Fin 24, star (v k) * u k).re := by
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Complex.mul_re, Complex.star_def]
  <;> ring

theorem G_pair_skew (u v : C24) :
    (∑ k : Fin 24, star (u k) * mv G v k) =
      -star (∑ k : Fin 24, star (v k) * mv G u k) := by
  have hG (k l : Fin 24) : (G l k : ℂ) = -(G k l : ℂ) := by
    have he := congrArg (fun A : Mat24 => A k l) KWCPhysFrame007.G_skew
    simpa using congrArg (fun r : ℝ => (r : ℂ)) he
  simp only [mv, Finset.mul_sum, star_sum, star_mul, star_star,
    Complex.star_def, map_sum, map_mul, Complex.conj_conj,
    Complex.conj_ofReal]
  simp only [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  rw [hG]
  ring

theorem mode_pair_re_swap (n : ℤ) (u v : C24) :
    (∑ k : Fin 24, star (u k) *
      ((n : ℂ) * v k - Complex.I * mv G v k)).re =
    (∑ k : Fin 24, star (v k) *
      ((n : ℂ) * u k - Complex.I * mv G u k)).re := by
  have hscalar : (∑ k : Fin 24, star (u k) * ((n : ℂ) * v k)) =
      (n : ℂ) * (∑ k : Fin 24, star (u k) * v k) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk; ring
  have hscalar' : (∑ k : Fin 24, star (v k) * ((n : ℂ) * u k)) =
      (n : ℂ) * (∑ k : Fin 24, star (v k) * u k) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk; ring
  have hI (a b : C24) : (∑ k : Fin 24, star (a k) * (Complex.I * mv G b k)) =
      Complex.I * (∑ k : Fin 24, star (a k) * mv G b k) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk; ring
  simp only [mul_sub, Finset.sum_sub_distrib, hscalar, hscalar', hI,
    Complex.sub_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
    Complex.I_im, zero_mul, sub_zero, one_mul, zero_sub]
  rw [pair_re_swap u v, G_pair_skew u v]
  simp only [star_neg, Complex.star_def, Complex.neg_im, Complex.conj_im, neg_neg]

theorem coefficient_hasDerivAt (h : ℝ) (hh : h ≠ 0) :
    HasDerivAt (fun x : ℝ => p x / (2 * x)) (-(1 / (2 * h ^ 2) + 1 / 2)) h := by
  have hp : HasDerivAt p (-(2 * h)) h := by
    simpa [p] using (hasDerivAt_const h (1 : ℝ)).sub ((hasDerivAt_id h).pow 2)
  have hd := hp.div ((hasDerivAt_id h).const_mul 2) (by simpa using hh)
  convert hd using 1 <;> simp only [id_eq, p] <;> field_simp <;> ring

theorem pair_affine (u v w : C24) (a b : ℝ) :
    (∑ k : Fin 24, star (u k) * ((a : ℂ) * v k - (b : ℂ) * w k)).re =
      a * (∑ k : Fin 24, star (u k) * v k).re -
        b * (∑ k : Fin 24, star (u k) * w k).re := by
  have he : (∑ k : Fin 24, star (u k) * ((a : ℂ) * v k - (b : ℂ) * w k)) =
      (a : ℂ) * (∑ k : Fin 24, star (u k) * v k) -
        (b : ℂ) * (∑ k : Fin 24, star (u k) * w k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem riccati_current_hasDerivAt
    (n : ℤ) (g : P) (hg : Dn n g)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let mg : ℝ → C24 := fun u =>
      (n : ℂ) • extend g u - Complex.I • mv G (extend g u)
    let J : ℝ → ℝ := fun u =>
      (p u / (2 * u)) * square (extend g u) -
        u * (∑ k : Fin 24, star (extend g u k) * mg u k).re
    HasDerivAt J
      (2 * (∑ k : Fin 24,
        star (heightDeriv g h k) *
          (((p h / (2 * h) : ℝ) : ℂ) * extend g h k -
            (h : ℂ) * mg h k)).re +
        (∑ k : Fin 24, star (extend g h k) *
          (((-(1 / (2 * h ^ 2) + 1 / 2) : ℝ) : ℂ) * extend g h k -
            mg h k)).re) h := by
  let E : ℝ → C24 := extend g
  let D : C24 := heightDeriv g h
  let W : ℝ → C24 := fun x => (n : ℂ) • E x - Complex.I • mv G (E x)
  let WD : C24 := (n : ℂ) • D - Complex.I • mv G D
  have hs := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg
  have hdiff : DifferentiableAt ℝ E h :=
    (hs.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨hh0, hh1⟩)
  have he (k : Fin 24) : HasDerivAt (fun x => E x k) (D k) h := by
    exact ((differentiableAt_pi.mp hdiff) k).hasDerivAt
  have hw (k : Fin 24) : HasDerivAt (fun x => W x k) (WD k) h := by
    have hv : HasDerivAt (fun x => mv G (E x) k) (mv G D k) h := by
      exact HasDerivAt.sum (fun l hl => (he l).const_mul (G k l : ℂ))
    exact ((he k).const_mul (n : ℂ)).sub (hv.const_mul Complex.I)
  have hsq : HasDerivAt (fun x => square (E x))
      (2 * (∑ k : Fin 24, star (D k) * E h k).re) h := by
    have ht := re_hasDerivAt (HasDerivAt.sum (u := Finset.univ) (fun k hk =>
      (star_hasDerivAt (he k)).mul (he k)))
    simp only [Finset.sum_add_distrib, Complex.add_re] at ht
    rw [pair_re_swap (E h) D] at ht
    simpa only [← square_pair, two_mul] using ht
  have hq : HasDerivAt (fun x => (∑ k : Fin 24, star (E x k) * W x k).re)
      (2 * (∑ k : Fin 24, star (D k) * W h k).re) h := by
    have ht := re_hasDerivAt (HasDerivAt.sum (u := Finset.univ) (fun k hk =>
      (star_hasDerivAt (he k)).mul (hw k)))
    simp only [Finset.sum_add_distrib, Complex.add_re] at ht
    have heq : (∑ k : Fin 24, star (E h k) * WD k).re =
        (∑ k : Fin 24, star (D k) * W h k).re :=
      mode_pair_re_swap n (E h) D
    rw [heq] at ht
    simpa only [two_mul] using ht
  have ht := ((coefficient_hasDerivAt h (ne_of_gt hh0)).mul hsq).sub
    ((hasDerivAt_id h).mul hq)
  convert ht using 1
  change 2 * (∑ k : Fin 24, star (D k) *
      (((p h / (2 * h) : ℝ) : ℂ) * E h k - (h : ℂ) * W h k)).re +
      (∑ k : Fin 24, star (E h k) *
        (((-(1 / (2 * h ^ 2) + 1 / 2) : ℝ) : ℂ) * E h k - W h k)).re =
    -(1 / (2 * h ^ 2) + 1 / 2) * square (E h) +
      p h / (2 * h) * (2 * (∑ k : Fin 24, star (D k) * E h k).re) -
      (1 * (∑ k : Fin 24, star (E h k) * W h k).re +
        h * (2 * (∑ k : Fin 24, star (D k) * W h k).re))
  rw [pair_affine]
  have hb := pair_affine (E h) (E h) (W h) (-(1 / (2 * h ^ 2) + 1 / 2)) 1
  simp only [Complex.ofReal_one, one_mul] at hb
  rw [hb]
  rw [square_pair]
  ring
end CPhysRiccatiCurrentDerivative145
