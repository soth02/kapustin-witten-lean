import KernelProductMajorant
import DiracMass

/-! Actual full-symbol bounds and the canonical regularization limit away
from the pole. No assigned kernel or assumed derivative identity is used. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelPointwise
open KWTargetPerturbation KWPrincipalSymbol KWDiracKernel
open KWKernelProductMajorant MeasureTheory Filter
open scoped Topology

private theorem integer_symbol_bound : ∀i:Fin 4,∀r c:Fin 8,|symbolInt i r c|≤1 := by
  decide +kernel

theorem symbol_bound (i : Fin 4) (r c : Fin 8) : |symbol i r c|≤1 := by
  have h := integer_symbol_bound i r c
  simp only [symbol,Matrix.map_apply]
  exact_mod_cast h

theorem numerator_bound (x : Point) (r c : Fin 8) : |numerator x r c|≤4*‖x‖ := by
  calc
    _ ≤ ∑i:Fin 4,|x i*symbol i c r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_i:Fin 4,‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (symbol_bound i c r) (abs_nonneg _)).trans
        (by simpa using norm_le_pi_norm x i)
    _ = _ := by simp

theorem denominator_pos_off_origin (epsilon : ℝ) (x : Point) (hx : x≠0) :
    0<denominator epsilon x := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have h := coordinate_norm_sq_le_sum x
  dsimp [denominator]
  nlinarith [sq_nonneg epsilon]

theorem kernel_bound (epsilon : ℝ) (x : Point) (hx : x≠0) (r c : Fin 8) :
    |kernel epsilon x r c|≤4*‖x‖^(-3:ℝ) := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hq := denominator_pos_off_origin epsilon x hx
  have hbase : ‖x‖^2≤denominator epsilon x := by
    dsimp [denominator]
    linarith [coordinate_norm_sq_le_sum x,sq_nonneg epsilon]
  have hden : ‖x‖^4≤(denominator epsilon x)^2 := by nlinarith [sq_nonneg (denominator epsilon x-‖x‖^2)]
  calc
    _ = |numerator x r c|/(denominator epsilon x)^2 := by
      rw [kernel,abs_div,abs_of_nonneg (sq_nonneg (denominator epsilon x))]
    _ ≤ (4*‖x‖)/(denominator epsilon x)^2 :=
      div_le_div_of_nonneg_right (numerator_bound x r c) (sq_nonneg _)
    _ ≤ (4*‖x‖)/‖x‖^4 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hn 4) hden
    _ = 4*‖x‖^(-3:ℝ) := by
      have hp : ‖x‖^(-3:ℝ)=((‖x‖^(3:ℕ))⁻¹) := by
        rw [Real.rpow_neg hn.le]
        exact congrArg Inv.inv (Real.rpow_natCast ‖x‖ 3)
      rw [hp]
      field_simp [hn.ne']
      ring

theorem kernel_tendsto_zero (x : Point) (hx : x≠0) (r c : Fin 8) :
    Tendsto (fun epsilon:ℝ=>kernel epsilon x r c) (𝓝 0) (𝓝 (kernel 0 x r c)) := by
  have hq := denominator_pos_off_origin 0 x hx
  exact (continuousAt_const.div
    (((continuousAt_id.pow 2).add continuousAt_const).pow 2)
    (pow_ne_zero 2 hq.ne')).tendsto

end KWKernelPointwise
