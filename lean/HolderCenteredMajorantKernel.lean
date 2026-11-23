import HolderCenteredMajorant

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWHolderCenteredMajorant
open KWTargetPerturbation KWDiracKernel KWKernelDerivativeBounds KWPrincipalSymbol
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Set Real Filter Metric

def derivativeIntegrand (epsilon : ℝ) (i : Fin 4) (r c : Fin 8)
    (eta w : Point→ℝ) (z : Point) : ℝ :=
  eta z*coordDeriv (fun z=>kernel epsilon z r c) z i*w z

theorem coordinate_derivative_measurable_ae (epsilon : ℝ) (i : Fin 4) (r c : Fin 8) :
    AEStronglyMeasurable (fun z : Point=>coordDeriv (fun z=>kernel epsilon z r c) z i) volume := by
  have hd := (denominator_smooth epsilon).continuous.measurable
  have hn := (numerator_smooth r c).continuous.measurable
  have hm : Measurable (fun z : Point=>symbol i c r/(denominator epsilon z)^2-
      4*z i*numerator z r c/(denominator epsilon z)^3) := by fun_prop
  apply hm.aestronglyMeasurable.congr
  filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with z hz
  have hzero : z≠0 := fun h=>hz 0 (congrFun h 0)
  exact (kernel_partial epsilon z (KWKernelPointwise.denominator_pos_off_origin epsilon z hzero).ne' i r c).symm

theorem derivative_integrand_measurable_ae (epsilon : ℝ) (i : Fin 4) (r c : Fin 8)
    (eta w : Point→ℝ) (he : Continuous eta) (hw : Continuous w) :
    AEStronglyMeasurable (derivativeIntegrand epsilon i r c eta w) volume :=
  (he.aestronglyMeasurable.mul (coordinate_derivative_measurable_ae epsilon i r c)).mul hw.aestronglyMeasurable

theorem derivative_integrand_pointwise (alpha epsilon A M : ℝ) (_ha : 0<alpha)
    (hA : 0≤A) (_hM : 0≤M) (i : Fin 4) (r c : Fin 8) (eta w : Point→ℝ)
    (heta : ∀z,|eta z|≤A) (hw : ∀z,|w z|≤M*‖z‖^alpha)
    (z : Point) (hz : z≠0) :
    ‖derivativeIntegrand epsilon i r c eta w z‖≤17*A*M*‖z‖^(-4+alpha) := by
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  unfold derivativeIntegrand
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ A*(17*‖z‖^(-4:ℝ))*(M*‖z‖^alpha) :=
      mul_le_mul (mul_le_mul (heta z) (kernel_derivative_bound epsilon z hz i r c)
        (abs_nonneg _) hA) (hw z) (abs_nonneg _) (by positivity)
    _ = _ := by rw [show (-4+alpha:ℝ)=(-4:ℝ)+alpha by ring,Real.rpow_add hn]; ring

theorem ball_derivative_integral (alpha R epsilon A M : ℝ) (ha : 0<alpha)
    (ha1 : alpha<1) (hR : 0≤R) (hA : 0≤A) (hM : 0≤M)
    (i : Fin 4) (r c : Fin 8) (eta w : Point→ℝ)
    (he : Continuous eta) (hwc : Continuous w)
    (heta : ∀z,|eta z|≤A) (hw : ∀z,|w z|≤M*‖z‖^alpha) :
    IntegrableOn (derivativeIntegrand epsilon i r c eta w) (ball 0 R) ∧
    (∫z in ball (0:Point) R,‖derivativeIntegrand epsilon i r c eta w z‖)≤
      17*A*M*marginConstant alpha*R^alpha := by
  let f := derivativeIntegrand epsilon i r c eta w
  have hb : ∀ᵐz : Point,‖(ball (0:Point) R).indicator f z‖≤
      (17*A*M)*productMajorant alpha R z := by
    filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with z hz
    by_cases hm : z∈ball (0:Point) R
    · rw [indicator_of_mem hm]
      have hn : ‖z‖≤R := (by simpa [mem_ball,dist_zero_right] using hm : ‖z‖<R).le
      have hzero : z≠0 := fun h=>hz 0 (congrFun h 0)
      exact (derivative_integrand_pointwise alpha epsilon A M ha hA hM i r c eta w heta hw z hzero).trans
        (mul_le_mul_of_nonneg_left (inverse_power_bound alpha R ha1 z hn hz) (by positivity))
    · rw [indicator_of_not_mem hm,norm_zero]
      exact mul_nonneg (by positivity) (product_nonneg alpha R z)
  have hi : Integrable ((ball (0:Point) R).indicator f) :=
    ((product_integrable alpha R ha).const_mul (17*A*M)).mono'
      ((derivative_integrand_measurable_ae epsilon i r c eta w he hwc).indicator measurableSet_ball) hb
  refine ⟨(integrable_indicator_iff measurableSet_ball).mp hi,?_⟩
  rw [←integral_indicator measurableSet_ball]
  have heq : (fun z=>(ball (0:Point) R).indicator (fun z=>‖f z‖) z)=
      (fun z=>‖(ball (0:Point) R).indicator f z‖) := by
    funext z
    by_cases hz : z∈ball (0:Point) R <;> simp [hz]
  rw [heq]
  calc
    _ ≤ ∫z : Point,(17*A*M)*productMajorant alpha R z :=
      integral_mono_ae hi.norm ((product_integrable alpha R ha).const_mul _) hb
    _ = _ := by rw [integral_const_mul,product_integral alpha R ha hR]; ring

end KWHolderCenteredMajorant

