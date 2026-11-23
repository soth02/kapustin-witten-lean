import CPhysData
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysRealification140
theorem square_realification (u : KWCPhys363.C24) :
    let x : Fin (24 + 24) → ℝ :=
      Fin.addCases (fun i => (u i).re) (fun i => (u i).im)
    KWCPhys363.square u = ∑ i : Fin (24 + 24), (x i) ^ 2 := by
  dsimp
  rw [Fin.sum_univ_add (a := 24) (b := 24)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  simp_rw [KWCPhys363.square, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, ← pow_two]
  exact Finset.sum_add_distrib
theorem quadratic_realification
    (A : Matrix (Fin 24) (Fin 24) ℂ) (u : KWCPhys363.C24) :
    let x : Fin (24 + 24) → ℝ :=
      Fin.addCases (fun i => (u i).re) (fun i => (u i).im)
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      Fin.addCases
        (fun r => Fin.addCases (fun q => (A r q).re) (fun q => -(A r q).im) j)
        (fun r => Fin.addCases (fun q => (A r q).im) (fun q => (A r q).re) j) i
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * A i j * u j).re =
      ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), Ar i j * x i * x j := by
  dsimp
  simp only [Fin.sum_univ_add (a := 24) (b := 24), Fin.addCases_left, Fin.addCases_right]
  have scalar (a b c : ℂ) :
      ((starRingEnd ℂ) a * b * c).re =
        b.re * a.re * c.re + (-b.im) * a.re * c.im +
        b.im * a.im * c.re + b.re * a.im * c.im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [Complex.re_sum, scalar, Finset.sum_add_distrib]
  ring
end CPhysRealification140
