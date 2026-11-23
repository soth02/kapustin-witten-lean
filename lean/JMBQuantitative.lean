import CPhysOriginalSpecifiedCartesianDerivatives183
import CPhysDomainPoleJetBound122
import CPhysDomainConnectionPoleWeight132
import CPhysDomainBnDensityBound125
set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace JMBQuantitative
open CPhysDomainPoleJetBound122 CPhysDomainConnectionPoleWeight132
open CPhysDomainBnDensityBound125

theorem cartesian_point_bounds (n : ℤ) (g : P) (F : Cartesian → C24)
    (h K0 K1 : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hv : ‖F ![s h, 0, h]‖ ≤ K0) (hd : ‖fderiv ℝ F ![s h, 0, h]‖ ≤ K1)
    (he : extend g h = F ![s h, 0, h])
    (hhD : heightDeriv g h = fderiv ℝ F ![s h, 0, h] ![-h / s h, 0, 1])
    (haD : angular n g h = fderiv ℝ F ![s h, 0, h] ![0, s h, 0]) :
    square (extend g h) ≤ 24 * (K0^2 + K1^2) ∧
    p h * square (heightDeriv g h) ≤ 24 * (K0^2 + K1^2) ∧
    square (angular n g h + (a h : ℂ) • mv L (extend g h)) ≤
      (2 * (24 * K1^2) + 8 * (24 * (K0^2 + K1^2))) * p h := by
  have hp : 0 ≤ p h := by unfold p; nlinarith [hh.1, hh.2]
  have hval : square (extend g h) ≤ 24 * (K0^2 + K1^2) := by
    rw [he]
    have hb := square_le_of_norm_le _ K0 hK0 hv
    nlinarith [sq_nonneg K1]
  have hmer : ‖fderiv ℝ F ![s h, 0, h] ![-h / s h, 0, 1]‖ ≤
      K1 * ‖(![-h / s h, 0, 1] : Cartesian)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hm := square_le_of_norm_le _ _ (mul_nonneg hK1 (norm_nonneg _)) hmer
  have hw : p h * square (heightDeriv g h) ≤ 24 * K1^2 := by
    rw [hhD]
    calc
      _ ≤ p h * (24 * (K1 * ‖(![-h / s h, 0, 1] : Cartesian)‖)^2) :=
        mul_le_mul_of_nonneg_left hm hp
      _ = (24 * K1^2) * (p h * ‖(![-h / s h, 0, 1] : Cartesian)‖^2) := by ring
      _ ≤ (24 * K1^2) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [s, p, neg_div] using weighted_velocity h hh
      _ = 24 * K1^2 := mul_one _
  have hs0 : 0 ≤ s h := Real.sqrt_nonneg _
  have hs2 : s h ^ 2 = p h := Real.sq_sqrt hp
  have hvel : ‖(![0, s h, 0] : Cartesian)‖ ≤ s h := by
    apply (pi_norm_le_iff_of_nonneg hs0).2
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg hs0, hs0]
  have han : ‖angular n g h‖ ≤ K1 * s h := by
    rw [haD]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hvel hK1)
  have hasq : square (angular n g h) ≤ (24 * K1^2) * p h := by
    have hb := square_le_of_norm_le _ _ (mul_nonneg hK1 hs0) han
    calc
      _ ≤ 24 * (K1 * s h)^2 := hb
      _ = (24 * K1^2) * p h := by rw [mul_pow, hs2]; ring
  have hc : square ((a h : ℂ) • mv L (extend g h)) ≤
      4 * p h * (24 * (K0^2 + K1^2)) := by
    rw [square_real_smul]
    calc
      _ ≤ a h ^ 2 * (24 * (K0^2 + K1^2)) :=
        mul_le_mul_of_nonneg_left ((square_L_le _).trans hval) (sq_nonneg _)
      _ ≤ (4 * p h) * (24 * (K0^2 + K1^2)) :=
        mul_le_mul_of_nonneg_right (a_square_le h ⟨hh.1.le, hh.2.le⟩) (by positivity)
  refine ⟨hval, ?_, ?_⟩
  · nlinarith [sq_nonneg K0]
  · have hb := square_add_le (angular n g h) ((a h : ℂ) • mv L (extend g h))
    nlinarith

end JMBQuantitative
