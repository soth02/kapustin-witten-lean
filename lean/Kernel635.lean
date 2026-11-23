import Binders635

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Convolution
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

/-- Kernel gradient: `fderiv (fun y => 1 / (4 π ‖y‖)) y = -(4 π ‖y‖³)⁻¹ ⟪y, ·⟫`. -/
noncomputable def K' (y : Space) : Space →L[ℝ] ℝ :=
  -((4 * Real.pi * ‖y‖ ^ 3)⁻¹ • innerSL ℝ y)

/-- Limit of the truncated derivatives `F'`. -/
noncomputable def g' (f : Space → ℝ) (x : Space) : Space →L[ℝ] ℝ :=
  -((dens f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR Space, volume] K') x)

/-- Sign/convention check: the limit derivative at 0 is the 618 candidate `newtonGrad0`. -/
theorem g'_zero (f : Space → ℝ) : g' f 0 = newtonGrad0 f := by
  unfold g' newtonGrad0
  congr 1
  rw [convolution_def, ← integral_indicator measurableSet_ball]
  congr 1
  funext t
  by_cases ht : t ∈ ball (0:Space) 1
  · simp only [dens, indicator_of_mem ht, K', zero_sub, norm_neg, map_neg, smul_neg, neg_neg]
    ext v
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, innerSL_apply, div_eq_mul_inv]
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.lsmul_apply, innerSL_apply, smul_eq_mul]
    ring
  · simp [dens, ht]

/-- The radial integral of the truncated `‖x‖⁻²` majorant. -/
theorem integral_k2 {R : ℝ} (hR : 0 < R) :
    ∫ x, k2 R x = 3 * (volume : Measure Space).real (ball 0 1) * R := by
  have h := integral_fun_norm_addHaar (volume : Measure Space)
    (fun y : ℝ => if y < R then (y ^ 2)⁻¹ else 0)
  have hk : k2 R = fun x => (fun y : ℝ => if y < R then (y ^ 2)⁻¹ else 0) ‖x‖ := rfl
  rw [hk, h, finrank_space]
  have hpt : ∀ y ∈ Ioi (0:ℝ), y ^ (3 - 1) • (if y < R then (y ^ 2)⁻¹ else 0)
      = (Iio R).indicator (fun _ => (1:ℝ)) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    by_cases hyR : y < R
    · simp [hyR, hy0]
    · simp [hyR]
  have hin : ∫ y in Ioi (0:ℝ), y ^ (3 - 1) • (if y < R then (y ^ 2)⁻¹ else 0) = R := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_indicator_const _ measurableSet_Iio]
    simp [Measure.real, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo,
      hR.le]
  rw [hin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- The one named Prop for clause (d): the volume of the unit ball of `Space` is at most `4π/3`
(Mathlib `InnerProductSpace.volume_ball`/`EuclideanSpace.volume_ball` family, VolumeOfBalls.lean;
no object on the accepted runtime LEAN_PATH). -/
def VolBallProp : Prop := (volume : Measure Space).real (ball 0 1) ≤ 4 * Real.pi / 3

set_option synthInstance.maxHeartbeats 200000 in
theorem newtonGrad0_norm_le (hV : VolBallProp) {f : Space → ℝ} {M0 M2 : ℝ}
    (hd : BallData f 0 1 M0 M2) : ‖newtonGrad0 f‖ ≤ M2 := by
  obtain ⟨U, _hU, _hBU, _hf, _hM0, hM2, _hb0, hb2⟩ := hd
  unfold newtonGrad0
  rw [norm_neg]
  have hbd : ∀ᵐ z ∂(volume.restrict (ball (0:Space) 1)),
      ‖(lap f z / (4 * Real.pi * ‖z‖ ^ 3)) • innerSL ℝ z‖ ≤ M2 / (4 * Real.pi) * k2 1 z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    refine (norm_smul_le (lap f z / (4 * Real.pi * ‖z‖ ^ 3)) (innerSL ℝ z)).trans ?_
    rw [innerSL_apply_norm]
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
    · rw [← h0, mul_zero]
      exact mul_nonneg (div_nonneg hM2 (by positivity)) (by unfold k2; split_ifs <;> positivity)
    · have hk : k2 1 z = (‖z‖ ^ 2)⁻¹ := by simp [k2, hz1]
      rw [hk, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < 4 * Real.pi * ‖z‖ ^ 3)]
      have hl : |lap f z| ≤ M2 := hb2 z (ball_subset_closedBall hz)
      have e : |lap f z| / (4 * Real.pi * ‖z‖ ^ 3) * ‖z‖ = |lap f z| / (4 * Real.pi) * (‖z‖ ^ 2)⁻¹ := by
        field_simp; ring
      rw [e]
      gcongr
  have hint : Integrable (fun z => M2 / (4 * Real.pi) * k2 1 z) (volume.restrict (ball (0:Space) 1)) :=
    ((k2_integrable one_pos).const_mul _).integrableOn
  refine (norm_integral_le_of_norm_le hint hbd).trans ?_
  rw [integral_const_mul]
  have hsupp : ∫ z in ball (0:Space) 1, k2 1 z = ∫ z, k2 1 z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : ¬ ‖z‖ < 1 := by simpa using hz
    simp [k2, this]
  rw [hsupp, integral_k2 one_pos]
  have hV' := hV
  unfold VolBallProp at hV'
  have hpi : 0 < Real.pi := Real.pi_pos
  calc M2 / (4 * Real.pi) * (3 * (volume : Measure Space).real (ball 0 1) * 1)
      ≤ M2 / (4 * Real.pi) * (3 * (4 * Real.pi / 3) * 1) := by gcongr
    _ = M2 := by field_simp

/-- (d) export, conditional on the open step and the named volume Prop. -/
theorem clause_d_of_step_vol (h : NewtonDerivAtZeroProp) (hV : VolBallProp) (f : Space → ℝ)
    (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) : ‖fderiv ℝ (newton f) 0‖ ≤ M2 :=
  (clause_d_iff_of_step h f M0 M2 hd).2 (newtonGrad0_norm_le hV hd)

/-- Satisfiability side of `VolBallProp`: the volume is positive, so the Prop is not the
degenerate `≤ 0`. -/
theorem vol_ball_pos : 0 < (volume : Measure Space).real (ball 0 1) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

end KWNewtonCutoff635
