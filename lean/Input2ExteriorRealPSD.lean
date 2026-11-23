import Input2L4Congruence1638
import Input2ExteriorPSD
open scoped BigOperators
set_option autoImplicit false
namespace Input2ExteriorRealPSD
theorem literal_real_psd (b k : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hk : k ≤ -1 ∨ 2 ≤ k)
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
          4 * (b ^ 2) * k ^ 2 - 4 * (b ^ 2) * k - 13 * (b ^ 2) + 8) / (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16)]]) (y : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, P i j * y i * y j := by
  have hx0 : 0 < b^2 := sq_pos_of_pos hb0
  have hx1 : b^2 < 1 := by nlinarith
  have hr : Real.sqrt (1-b^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hs : Real.sqrt (2:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hb : b ≠ 0 := ne_of_gt hb0
  have henz : ∀ i, e i ≠ 0 := by
    rw [he]
    intro i
    fin_cases i
    · norm_num
    · exact div_ne_zero hr hs
    · exact mul_ne_zero hr hb
    · exact div_ne_zero hb hs
  have hc := Input2L4Congruence1638.literal_congruence b k hb0 hb1 P R e hP he hR
  rw [Input2L4Sylvester604.quad_congr P e henz y]
  simp_rw [hc]
  rw [hR]
  exact Input2ExteriorModes.exterior_psd (b^2) k hx0 hx1 hk (fun i => y i / e i)
end Input2ExteriorRealPSD
