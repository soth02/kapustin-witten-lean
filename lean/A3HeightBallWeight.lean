import A3EuclideanPhysicalL4

noncomputable section
namespace KWA3HeightBallWeight
open KWTargetPerturbation KWTargetEnergy KWA3EuclideanCoordinates
open KWA3EuclideanPhysicalL4 MeasureTheory Set Filter Metric
open scoped ENNReal

theorem height_ball_bounds (p q : Point) (hp : p ∈ halfSpace)
    (hq : q ∈ euclideanBall p (p 3/4)) :
    0 < q 3 ∧ q 3 ≤ (5/4 : ℝ)*p 3 := by
  have hd := (dist_le_pi_dist q p (3 : Fin 4)).trans_lt
    (euclideanBall_subset_ball p (p 3/4) hq)
  rw [Real.dist_eq] at hd
  have hh : 0 < p 3 := hp
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hd
  constructor <;> linarith

theorem weight_comparison (nu h y : ℝ) (hnu : 0 ≤ nu) (hh : 0 < h)
    (hy : 0 < y) (hyh : y ≤ (5/4 : ℝ)*h) :
    weight nu y ≤ (5/4 : ℝ)^nu * weight nu h := by
  have hr : y/(1+y) ≤ (5/4 : ℝ)*(h/(1+h)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by linarith : 0 < 1+y) (by linarith : 0 < 1+h)).mpr
    nlinarith [mul_pos hh hy]
  have hb : 0 ≤ y/(1+y) := le_of_lt (div_pos hy (by linarith))
  have hh0 : 0 ≤ h/(1+h) := le_of_lt (div_pos hh (by linarith))
  simpa only [weight,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5/4) hh0] using
    Real.rpow_le_rpow hb hr hnu

/-- The local height factor is obtained from the global normalized L4 norm.
No regularity, PDE or field measurability is needed for this norm comparison. -/
theorem height_ball_l4_bound (f : Point → EuclideanState) (nu : ℝ)
    (hnu : 0 ≤ nu) (p : Point) (hp : p ∈ halfSpace) :
    eLpNorm f 4 (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))) ≤
      ENNReal.ofReal ((5/4 : ℝ)^nu * weight nu (p 3)) *
        eLpNorm (fun q => (weight nu (q 3))⁻¹ • f q) 4 halfSpaceMeasure := by
  let a := (5/4 : ℝ)^nu * weight nu (p 3)
  have hloc : eLpNorm f 4 (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))) ≤
      ENNReal.ofReal a * eLpNorm (fun q => (weight nu (q 3))⁻¹ • f q) 4
        (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 4
    filter_upwards [ae_restrict_mem (by
      have hc : Continuous (fun q : Point => (WithLp.equiv 2 Point).symm (q-p)) :=
        (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).comp (continuous_id.sub continuous_const)
      exact (isOpen_lt hc.norm continuous_const).measurableSet :
        MeasurableSet (euclideanBall p (p 3/4)))] with q hq
    obtain ⟨hy,hyh⟩ := height_ball_bounds p q hp hq
    have hw : 0 < weight nu (q 3) := Real.rpow_pos_of_pos (div_pos hy (by linarith)) _
    have he : f q = weight nu (q 3) • ((weight nu (q 3))⁻¹ • f q) := by
      rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hw),one_smul]
    calc
      ‖f q‖ = weight nu (q 3) * ‖(weight nu (q 3))⁻¹ • f q‖ := by
        conv_lhs => rw [he]
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
      _ ≤ a * ‖(weight nu (q 3))⁻¹ • f q‖ :=
        mul_le_mul_of_nonneg_right (weight_comparison nu (p 3) (q 3) hnu hp hy hyh) (norm_nonneg _)
  exact hloc.trans (mul_le_mul_left' (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

end KWA3HeightBallWeight
