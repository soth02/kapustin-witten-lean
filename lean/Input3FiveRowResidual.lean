import Input3PhysicalAction
import Input3SeparatedKernel

open GmOffDiagSym159 GmOffDiagOverlap159 KWTargetPerturbation
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3FiveRowResidual

/-- The physical first-order combination after multiplying the height-weighted
symbol on the left by the transpose of its fourth principal matrix. -/
def residual (b : Fin 5 → M24) : M24 :=
  b 4 - Ac * b 0 + (Jc 0 * b 1 + Jc 1 * b 2 + Jc 2 * b 3)

private theorem residual_smul (b : Fin 5 → M24) (c : ℂ) :
    residual (fun i => c • b i) = c • residual b := by
  simp only [residual, mul_smul_comm, smul_add, smul_sub]

/-- At unequal heights the actual five Fourier rows have zero normalized residual.
This takes the identity through the convergent series, including its 1/216 factor. -/
theorem separated {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s)
    (hs4 : s < 4) (hne : y ≠ s) (r : Fin 3 → ℝ) :
    residual (fun i => Input3PhysicalKernel.complexRow i (y,s) r) = 0 := by
  let c (n : Fin 3 → ℤ) := (1/216 : ℂ) * ephase r n
  let b (n : Fin 3 → ℤ) (i : Fin 5) := Input3SeparatedKernel.coeff i y s n
  let g (i : Fin 5) := Input3PhysicalKernel.complexRow i (y,s) r
  have row (i : Fin 5) : HasSum (fun n => c n • b n i) (g i) := by
    apply Pi.hasSum.mpr
    intro k
    apply Pi.hasSum.mpr
    intro l
    simpa only [c, b, Matrix.smul_apply, smul_eq_mul, mul_assoc] using
      Input3SeparatedKernel.entry_series i hy hy4 hs hs4 hne k l r
  have htotal : HasSum (fun n => residual (fun i => c n • b n i)) (residual g) :=
    ((row 4).sub ((row 0).mul_left Ac)).add
      ((((row 1).mul_left (Jc 0)).add ((row 2).mul_left (Jc 1))).add ((row 3).mul_left (Jc 2)))
  have hzero (n : Fin 3 → ℤ) : residual (fun i => c n • b n i) = 0 := by
    rw [residual_smul]
    have hz : residual (b n) = 0 :=
      Input3PhysicalKernel.symbol_residual (if s ≤ y then kPlus n y s else kMinus n y s) n y
    rw [hz, smul_zero]
  simp_rw [hzero] at htotal
  exact htotal.unique hasSum_zero

end Input3FiveRowResidual
