import FirstDerivativeAssemblyActual

/-! Translation estimates for the exterior differentiated kernel. The source
is translated, never differentiated. The two reflected support indicators
keep the bound finite on the original four-dimensional volume measure. -/
noncomputable section
set_option autoImplicit false
namespace KWKernelDerivativeHolder
open KWTargetPerturbation KWDiracKernel KWKernelDerivativeFar
open KWFirstDerivativeAssembly KWKernelDerivativeMean KWHolderCenteredMajorant
open MeasureTheory Set Filter
open scoped Topology ContDiff

theorem compact_source_l1_difference (alpha M : ℝ) (hM : 0 ≤ M)
    (g : Point → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha) (x y : Point) :
    (∫ z : Point, |g (x-z)-g (y-z)|) ≤
      2 * volume.real (tsupport g) * M * ‖x-y‖^alpha := by
  classical
  let I : Point → ℝ := (tsupport g).indicator (fun _ => 1)
  have hI : Integrable I volume :=
    (integrable_indicator_iff hgs.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr hgs.measure_lt_top))
  have hgi : Integrable g volume := hgc.integrable_of_hasCompactSupport hgs
  have hd : Integrable (fun z => |g (x-z)-g (y-z)|) volume :=
    ((hgi.comp_sub_left x).sub (hgi.comp_sub_left y)).norm
  have hmajor : Integrable (fun z => (M*‖x-y‖^alpha)*(I (x-z)+I (y-z))) volume :=
    ((hI.comp_sub_left x).add (hI.comp_sub_left y)).const_mul _
  have hp (z : Point) : |g (x-z)-g (y-z)| ≤
      (M*‖x-y‖^alpha)*(I (x-z)+I (y-z)) := by
    have hh : |g (x-z)-g (y-z)| ≤ M*‖x-y‖^alpha := by
      simpa only [sub_sub_sub_cancel_right] using hg (x-z) (y-z)
    have hn : 0 ≤ M*‖x-y‖^alpha := mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hx : x-z ∈ tsupport g
    · by_cases hy : y-z ∈ tsupport g
      · simp only [I, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
        linarith
      · simpa only [I, Set.indicator_of_mem hx, Set.indicator_of_not_mem hy,
          add_zero, mul_one] using hh
    · by_cases hy : y-z ∈ tsupport g
      · simpa only [I, Set.indicator_of_not_mem hx, Set.indicator_of_mem hy,
          zero_add, mul_one] using hh
      · have hx0 : g (x-z)=0 := by
          by_contra h; exact hx (subset_tsupport g h)
        have hy0 : g (y-z)=0 := by
          by_contra h; exact hy (subset_tsupport g h)
        simp [I, hx, hy, hx0, hy0]
  calc
    _ ≤ ∫ z : Point, (M*‖x-y‖^alpha)*(I (x-z)+I (y-z)) :=
      integral_mono hd hmajor hp
    _ = (M*‖x-y‖^alpha) * ((∫ z : Point, I z)+(∫ z : Point, I z)) := by
      rw [integral_const_mul, integral_add (hI.comp_sub_left x) (hI.comp_sub_left y),
        integral_sub_left_eq_self I volume x, integral_sub_left_eq_self I volume y]
    _ = _ := by
      rw [show (∫ z : Point, I z)=volume.real (tsupport g) from
        integral_indicator_one hgs.measurableSet]
      ring

theorem far_derivative_holder (epsilon alpha A delta M : ℝ)
    (hA : 0 ≤ A) (hd : 0 < delta) (hM : 0 ≤ M)
    (eta g : Point → ℝ) (he : Continuous eta) (hgc : Continuous g)
    (hgs : HasCompactSupport g) (hetac : ∀ z, |1-eta z| ≤ A)
    (hp : EqOn eta (fun _ => 1) (Metric.ball (0:Point) delta))
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha)
    (i : Fin 4) (r c : Fin 8) (x y : Point) :
    |farDerivative epsilon eta g i r c x - farDerivative epsilon eta g i r c y| ≤
      (34*A*delta^(-4:ℝ)*volume.real (tsupport g)*M)*‖x-y‖^alpha := by
  have hgi : Integrable g volume := hgc.integrable_of_hasCompactSupport hgs
  have hx := far_integrable epsilon A delta hA hd eta g he hgc hgi hetac hp i r c x
  have hy := far_integrable epsilon A delta hA hd eta g he hgc hgi hetac hp i r c y
  have hdiff : Integrable (fun z => |g (x-z)-g (y-z)|) volume :=
    ((hgi.comp_sub_left x).sub (hgi.comp_sub_left y)).norm
  have hC : 0 ≤ 17*A*delta^(-4:ℝ) := by positivity
  unfold farDerivative
  rw [← integral_sub hx hy, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖farKernel epsilon eta i r c z*g (x-z) -
        farKernel epsilon eta i r c z*g (y-z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (17*A*delta^(-4:ℝ))*|g (x-z)-g (y-z)| := by
      apply integral_mono (hx.sub hy).norm (hdiff.const_mul _)
      intro z
      change ‖farKernel epsilon eta i r c z*g (x-z) -
        farKernel epsilon eta i r c z*g (y-z)‖ ≤ _
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (far_kernel_bound epsilon A delta hA hd eta hetac hp i r c z) (abs_nonneg _)
    _ = (17*A*delta^(-4:ℝ))*(∫ z, |g (x-z)-g (y-z)|) := integral_const_mul _ _
    _ ≤ (17*A*delta^(-4:ℝ))*(2*volume.real (tsupport g)*M*‖x-y‖^alpha) :=
      mul_le_mul_of_nonneg_left (compact_source_l1_difference alpha M hM g hgc hgs hg x y) hC
    _ = _ := by ring

theorem contact_holder (alpha M : ℝ) (eta g : Point → ℝ)
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha)
    (i : Fin 4) (r c : Fin 8) (x y : Point) :
    |contactMean eta i r c*g x-contactMean eta i r c*g y| ≤
      (|contactMean eta i r c| * M)*‖x-y‖^alpha := by
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hg x y) (abs_nonneg _)).trans_eq (by ring)

end KWKernelDerivativeHolder
