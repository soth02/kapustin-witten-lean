import Input1HiggsTDeriv063
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1Case4PairHomog064

theorem higgs_smul (c : ℝ) (hc : 0 < c) (q : Space) (i : Fin 3) :
    modelHiggs (c • q) i = c⁻¹ • modelHiggs q i := by
  have hq : modelQ (c • q) = c ^ 2 * modelQ q := by
    simp [modelQ, PiLp.smul_apply, smul_eq_mul]
    ring
  have hd : 2 * (c * q 2) * (c ^ 2 * modelQ q) = c ^ 3 * (2 * q 2 * modelQ q) := by ring
  ext j
  by_cases hy : q 2 = 0
  · fin_cases i <;> fin_cases j <;>
      simp [modelHiggs, hq, sigma, EuclideanSpace.single_apply, PiLp.smul_apply,
        smul_eq_mul, hy]
  by_cases hQ : modelQ q = 0
  · fin_cases i <;> fin_cases j <;>
      simp [modelHiggs, hq, sigma, EuclideanSpace.single_apply, PiLp.smul_apply,
        smul_eq_mul, hQ]
  fin_cases i <;> fin_cases j <;>
    simp [modelHiggs, hq, sigma, EuclideanSpace.single_apply, PiLp.smul_apply,
      smul_eq_mul, hd] <;> field_simp [hc.ne', hy, hQ] <;> ring

theorem pairing_smul (lambda : ℝ) (psi : Space → V) (c : ℝ) (hc : 0 < c) (x : Space)
    (hpsi : psi (c • x) = c ^ (-lambda) • psi x) :
    (∑ j : Fin 3, (((modelHiggs (c • x) 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs (c • x) 1 j : ℝ) : ℂ)) *
      (((psi (c • x) ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi (c • x) ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) =
    c ^ (-(1 + lambda)) •
      (∑ j : Fin 3, (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) := by
  have he : c ^ (-(1 + lambda)) = c⁻¹ * c ^ (-lambda) := by
    rw [neg_add, Real.rpow_add hc, Real.rpow_neg_one]
  rw [he, hpsi, higgs_smul c hc x 0, higgs_smul c hc x 1]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem pairing_differentiableAt (psi : Space → V) (x : Space) (hx : 0 < x 2)
    (hpsi : DifferentiableAt ℝ psi x) :
    DifferentiableAt ℝ (fun y : Space => ∑ j : Fin 3,
        (((modelHiggs y 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs y 1 j : ℝ) : ℂ)) *
        (((psi y ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi y ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) x := by
  apply DifferentiableAt.sum
  intro j _
  have ha (i : Fin 3) (hi : i ≠ 2) :
      DifferentiableAt ℝ (fun y : Space => (modelHiggs y i j : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (Input1HiggsTDeriv063.higgs_tderiv x hx i j hi).1
  have hp (i : Fin 8) :
      DifferentiableAt ℝ (fun y : Space => (psi y (i, j) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      ((differentiableAt_piLp 2).mp hpsi (i, j))
  simpa only [div_eq_mul_inv] using
    (((ha 0 (by decide)).sub ((ha 1 (by decide)).const_mul Complex.I)).mul
      ((hp 4).sub ((hp 5).const_mul Complex.I))).mul_const ((2 : ℂ)⁻¹)

end Input1Case4PairHomog064
