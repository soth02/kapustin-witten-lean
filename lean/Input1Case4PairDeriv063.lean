import Input1HiggsTDeriv063
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1Case4PairDeriv063

/-- Step (1): a coordinate of `psi`, viewed in `ℂ`, has derivative
`ofRealCLM ∘ proj k ∘ fderiv psi q`. -/
theorem coordC_hasFDerivAt (psi : Space → V) (q : Space)
    (hpsi : DifferentiableAt ℝ psi q) (k : Fin 8 × Fin 3) :
    HasFDerivAt (fun x : Space => ((psi x k : ℝ) : ℂ))
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj k : V →L[ℝ] ℝ)).comp (fderiv ℝ psi q)) q :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj k : V →L[ℝ] ℝ)).hasFDerivAt.comp q
    hpsi.hasFDerivAt

/-- Step (2): the accepted Higgs `t`-derivative, transported to `ℂ`. -/
theorem higgsC_hasFDerivAt (q : Space) (hq : 0 < q 2) (i j : Fin 3) (hi : i ≠ 2) :
    HasFDerivAt (fun x : Space => ((modelHiggs x i j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun x : Space => modelHiggs x i j) q)) q :=
  Complex.ofRealCLM.hasFDerivAt.comp q
    ((Input1HiggsTDeriv063.higgs_tderiv q hq i j hi).1.hasFDerivAt)

/-- Step (3), one summand: differentiability and the value of its derivative at `sigma 2`. -/
theorem summand_tderiv (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hpsi : DifferentiableAt ℝ psi q) (j : Fin 3) :
    DifferentiableAt ℝ (fun x : Space =>
        (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) q ∧
    fderiv ℝ (fun x : Space =>
        (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2)
      q (sigma 2) =
    (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((fderiv ℝ psi q (sigma 2) ((4 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ psi q (sigma 2) ((5 : Fin 8), j) : ℝ) : ℂ)) / 2 +
    2 * ((modelHiggs q 2 2 : ℝ) : ℂ) *
      ((((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
        (((psi q ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi q ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) := by
  have h0 := Input1HiggsTDeriv063.higgs_tderiv q hq 0 j (by decide)
  have h1 := Input1HiggsTDeriv063.higgs_tderiv q hq 1 j (by decide)
  have hA0 := higgsC_hasFDerivAt q hq 0 j (by decide)
  have hA1 := higgsC_hasFDerivAt q hq 1 j (by decide)
  have hP4 := coordC_hasFDerivAt psi q hpsi ((4 : Fin 8), j)
  have hP5 := coordC_hasFDerivAt psi q hpsi ((5 : Fin 8), j)
  have hphi := hA0.sub (hA1.const_mul Complex.I)
  have hg := hP4.sub (hP5.const_mul Complex.I)
  have hprod := (hphi.mul hg).mul_const ((2 : ℂ)⁻¹)
  have hfun : (fun x : Space =>
        (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) =
      (fun x : Space =>
        (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) *
          (2 : ℂ)⁻¹) := by
    funext x
    rw [div_eq_mul_inv]
  rw [hfun]
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    PiLp.proj_apply, smul_eq_mul, h0.2, h1.2]
  push_cast
  ring

/-- The exact planner target. -/
theorem case4_pairing_tderiv (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hpsi : DifferentiableAt ℝ psi q) :
    fderiv ℝ (fun x : Space => ∑ j : Fin 3,
        (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2)
      q (sigma 2) =
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((fderiv ℝ psi q (sigma 2) ((4 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ psi q (sigma 2) ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) +
    2 * ((modelHiggs q 2 2 : ℝ) : ℂ) *
      (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
        (((psi q ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi q ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) := by
  have hsum := HasFDerivAt.sum (u := Finset.univ) (x := q)
    (A := fun (j : Fin 3) (x : Space) =>
        (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2)
    (fun j _ => (summand_tderiv psi q hq hpsi j).1.hasFDerivAt)
  rw [hsum.fderiv, ContinuousLinearMap.sum_apply]
  simp only [fun j => (summand_tderiv psi q hq hpsi j).2]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

end Input1Case4PairDeriv063
