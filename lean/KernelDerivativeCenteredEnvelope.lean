import KernelDerivativeParameter
import HolderCenteredMajorantKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A scalar integral controlling the derivative error uniformly in the
evaluation point. The positive Holder margin makes its majorant integrable. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelDerivativeCentered
open KWTargetPerturbation KWDiracKernel KWKernelDerivativeBounds KWKernelDerivativeParameter
open KWHolderCenteredMajorant MeasureTheory Set Filter Metric Real
open KWStaticKWDerivatives (coordDeriv)
open scoped Topology

def parameterEnvelope (alpha epsilon : ℝ) (eta : Point → ℝ)
    (i : Fin 4) (r c : Fin 8) (z : Point) : ℝ :=
  |eta z| * |coordDeriv (fun q => kernel epsilon q r c) z i -
    coordDeriv (fun q => kernel 0 q r c) z i| * ‖z‖^alpha

theorem envelope_nonneg (alpha epsilon : ℝ) (eta : Point → ℝ)
    (i : Fin 4) (r c : Fin 8) (z : Point) :
    0 ≤ parameterEnvelope alpha epsilon eta i r c z := by
  unfold parameterEnvelope
  positivity

theorem envelope_measurable (alpha epsilon : ℝ) (eta : Point → ℝ)
    (he : Continuous eta) (i : Fin 4) (r c : Fin 8) :
    AEStronglyMeasurable (parameterEnvelope alpha epsilon eta i r c) volume :=
  (he.aestronglyMeasurable.norm.mul
    ((coordinate_derivative_measurable_ae epsilon i r c).sub
      (coordinate_derivative_measurable_ae 0 i r c)).norm).mul
        (measurable_norm.pow_const alpha).aestronglyMeasurable

theorem envelope_majorant (alpha R epsilon A : ℝ) (ha1 : alpha < 1) (hA : 0 ≤ A)
    (eta : Point → ℝ) (heta : ∀ z, |eta z| ≤ A)
    (hs : Function.support eta ⊆ ball (0:Point) R) (i : Fin 4) (r c : Fin 8) :
    ∀ᵐ z : Point, parameterEnvelope alpha epsilon eta i r c z ≤
      34*A*productMajorant alpha R z := by
  filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with z hz
  by_cases he : eta z = 0
  · simp only [parameterEnvelope, he, abs_zero, zero_mul]
    exact mul_nonneg (by positivity) (product_nonneg alpha R z)
  · have hnz : z ≠ 0 := fun hh => hz 0 (congrFun hh 0)
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hnz
    have hR : ‖z‖ ≤ R := (by
      simpa [mem_ball, dist_zero_right] using hs he : ‖z‖ < R).le
    have hd : |coordDeriv (fun q => kernel epsilon q r c) z i -
        coordDeriv (fun q => kernel 0 q r c) z i| ≤ 34*‖z‖^(-4:ℝ) :=
      (abs_sub _ _).trans ((add_le_add (kernel_derivative_bound epsilon z hnz i r c)
        (kernel_derivative_bound 0 z hnz i r c)).trans_eq (by ring))
    calc
      _ ≤ A*(34*‖z‖^(-4:ℝ))*‖z‖^alpha :=
        mul_le_mul_of_nonneg_right (mul_le_mul (heta z) hd (abs_nonneg _) hA) (by positivity)
      _ = 34*A*‖z‖^(-4+alpha) := by rw [Real.rpow_add hn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_power_bound alpha R ha1 z hR hz) (by positivity)

theorem envelope_integrable (alpha R epsilon A : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hA : 0 ≤ A) (eta : Point → ℝ) (he : Continuous eta)
    (heta : ∀ z, |eta z| ≤ A) (hs : Function.support eta ⊆ ball (0:Point) R)
    (i : Fin 4) (r c : Fin 8) : Integrable (parameterEnvelope alpha epsilon eta i r c) := by
  apply ((product_integrable alpha R ha).const_mul (34*A)).mono'
    (envelope_measurable alpha epsilon eta he i r c)
  filter_upwards [envelope_majorant alpha R epsilon A ha1 hA eta heta hs i r c] with z hz
  simpa only [Real.norm_of_nonneg (envelope_nonneg alpha epsilon eta i r c z)] using hz

theorem integral_envelope_tendsto_zero (alpha R A : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hA : 0 ≤ A) (eta : Point → ℝ) (he : Continuous eta)
    (heta : ∀ z, |eta z| ≤ A) (hs : Function.support eta ⊆ ball (0:Point) R)
    (i : Fin 4) (r c : Fin 8) :
    Tendsto (fun epsilon : ℝ => ∫ z, parameterEnvelope alpha epsilon eta i r c z)
      (𝓝 0) (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := 𝓝 (0:ℝ))
    (F := fun epsilon z => parameterEnvelope alpha epsilon eta i r c z)
    (f := fun _ : Point => (0:ℝ))
    (bound := fun z => 34*A*productMajorant alpha R z)
    (Eventually.of_forall (fun epsilon => envelope_measurable alpha epsilon eta he i r c))
    (by
      apply Eventually.of_forall
      intro epsilon
      filter_upwards [envelope_majorant alpha R epsilon A ha1 hA eta heta hs i r c] with z hz
      simpa only [Real.norm_of_nonneg (envelope_nonneg alpha epsilon eta i r c z)] using hz)
    ((product_integrable alpha R ha).const_mul (34*A)) (by
      filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with z hz
      have hnz : z ≠ 0 := fun hh => hz 0 (congrFun hh 0)
      have hh := (kernel_derivative_tendsto_zero z hnz i r c).sub_const
        (coordDeriv (fun q => kernel 0 q r c) z i)
      simpa [parameterEnvelope, Real.norm_eq_abs] using
        (tendsto_const_nhds.mul hh.norm).mul (tendsto_const_nhds (x := ‖z‖^alpha)))
  simpa using ht

end KWKernelDerivativeCentered
