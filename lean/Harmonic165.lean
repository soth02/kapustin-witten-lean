import HessianAttempt165

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace PoissonInterior165

theorem kernel_lap_zero (x : E) (w : PoissonC161.S) (hne : x ≠ (w : E)) :
    KWP7Ball459.lap (fun z => PoissonC161.areaKernel z w) x = 0 := by
  have hn : ‖x - (w : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hw : ‖(w : E)‖ = 1 := by simpa using w.property
  have hq : ∑ i : Fin 3, (x i - (w : E) i) ^ 2 = ‖x - (w : E)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have hxnorm : ∑ i : Fin 3, x i ^ 2 = ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hwnorm : ∑ i : Fin 3, (w : E) i ^ 2 = 1 := by
    calc
      _ = ‖(w : E)‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      _ = 1 := by rw [hw]; norm_num
  have hrel : -‖x - (w : E)‖ ^ 2 +
      2 * (∑ i : Fin 3, x i * (x i - (w : E) i)) + (1 - ‖x‖ ^ 2) = 0 := by
    rw [← hq, ← hxnorm, ← hwnorm]
    simp only [Fin.sum_univ_three]
    ring
  change (∑ i : Fin 3, jet2 x w (KWP7Ball459.axis i) (KWP7Ball459.axis i)) = 0
  simp_rw [jet2_diagonal_attempt x w _ hne]
  simp only [KWP7Ball459.axis, EuclideanSpace.norm_single, norm_one, one_pow,
    innerSL_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
    PiLp.sub_apply, mul_one]
  have halgebra :
      (∑ i : Fin 3, (1 / (4 * Real.pi)) *
        (-2 / ‖x - (w : E)‖ ^ 3 +
         12 * x i * (x i - (w : E) i) / ‖x - (w : E)‖ ^ 5 -
         3 * (1 - ‖x‖ ^ 2) / ‖x - (w : E)‖ ^ 5 +
         15 * (1 - ‖x‖ ^ 2) * (x i - (w : E) i) ^ 2 / ‖x - (w : E)‖ ^ 7)) =
      (1 / (4 * Real.pi)) *
        (-6 / ‖x - (w : E)‖ ^ 3 +
         12 * (∑ i : Fin 3, x i * (x i - (w : E) i)) / ‖x - (w : E)‖ ^ 5 -
         9 * (1 - ‖x‖ ^ 2) / ‖x - (w : E)‖ ^ 5 +
         15 * (1 - ‖x‖ ^ 2) * (∑ i : Fin 3, (x i - (w : E) i) ^ 2) /
           ‖x - (w : E)‖ ^ 7) := by
    simp only [Fin.sum_univ_three]
    ring
  rw [halgebra, hq]
  have hc :
      -6 / ‖x - (w : E)‖ ^ 3 +
        12 * (∑ i : Fin 3, x i * (x i - (w : E) i)) / ‖x - (w : E)‖ ^ 5 -
        9 * (1 - ‖x‖ ^ 2) / ‖x - (w : E)‖ ^ 5 +
        15 * (1 - ‖x‖ ^ 2) * ‖x - (w : E)‖ ^ 2 / ‖x - (w : E)‖ ^ 7 =
      6 * (-‖x - (w : E)‖ ^ 2 +
        2 * (∑ i : Fin 3, x i * (x i - (w : E) i)) + (1 - ‖x‖ ^ 2)) /
        ‖x - (w : E)‖ ^ 5 := by
    field_simp [hn]
    <;> ring
  rw [hc, hrel]
  simp

end PoissonInterior165
