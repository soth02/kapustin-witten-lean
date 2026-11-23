import Input2ExteriorRealPSD
import Input2L4Cplx604
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace Input2ExteriorComplexPSD
theorem literal_complex_psd (b k : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hk : k ≤ -1 ∨ 2 ≤ k)
    (P R : Fin 4 → Fin 4 → ℝ) (e : Fin 4 → ℝ)
    (hP : P = let r := Real.sqrt (1-b^2); let s := Real.sqrt 2; ![![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b],
 ![-s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*(b^2+1)/b, -b*(2*k-1)/(2*r)],
 ![-(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*r*(b^2+2)/b^2],
 ![-s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/16]])
    (he : e = ![1, Real.sqrt (1-b^2) / Real.sqrt 2, Real.sqrt (1-b^2)*b, b / Real.sqrt 2])
    (hR : R = ![![(12 * (b ^ 2) ^ 2 * k - 5 * (b ^ 2) ^ 2 - 4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k - 3 * (b ^ 2) - 8) /
          (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16, (b ^ 2) - 1, -(2 * (b ^ 2) * k - (b ^ 2) - 2) / 2, (b ^ 2) - 1],
      ![(b ^ 2) - 1, (1 - (b ^ 2)) / 2 * ((4 * (b ^ 2) ^ 2 * k - 9 * (b ^ 2) ^ 2 - 4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k + 13 * (b ^ 2) - 8) /
          (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16), ((b ^ 2) - 1) * ((b ^ 2) + 1), -((b ^ 2) * (2 * k - 1)) / 4],
      ![-(2 * (b ^ 2) * k - (b ^ 2) - 2) / 2, ((b ^ 2) - 1) * ((b ^ 2) + 1), (b ^ 2) * (1 - (b ^ 2)) * ((4 * (b ^ 2) ^ 2 * k - 9 * (b ^ 2) ^ 2 -
          4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k + 21 * (b ^ 2) - 16) / (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16),
        ((b ^ 2) - 1) * ((b ^ 2) + 2)],
      ![(b ^ 2) - 1, -((b ^ 2) * (2 * k - 1)) / 4, ((b ^ 2) - 1) * ((b ^ 2) + 2), (b ^ 2) / 2 * (-(4 * (b ^ 2) ^ 2 * k + 5 * (b ^ 2) ^ 2 +
          4 * (b ^ 2) * k ^ 2 - 4 * (b ^ 2) * k - 13 * (b ^ 2) + 8) / (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16)]]) (x : EuclideanSpace ℂ (Fin 4)) :
    0 ≤ (⟪x, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
      (fun i => ∑ j : Fin 4, (P i j : ℂ) * x j)⟫_ℂ).re := by
  rw [Input2L4Cplx604.re_inner_real_matrix P x x]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
  exact add_nonneg
    (Input2ExteriorRealPSD.literal_real_psd b k hb0 hb1 hk P R e hP he hR (fun i => (x i).re))
    (Input2ExteriorRealPSD.literal_real_psd b k hb0 hb1 hk P R e hP he hR (fun i => (x i).im))
end Input2ExteriorComplexPSD
