import KerRealKCIntWeightedDisk226
import KerRealKCIntHeightSlice226
import KerRealKCIntWeightRatio224
import KerRealKCIntOffCone223
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntActualDisk227
open MeasureTheory
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open scoped ENNReal ContDiff

theorem weight_pos (d : Data) (M : ℝ) (w : SpatialPoint → ℝ)
    (hW : WeightBound d.a M w) (z : SpatialPoint) (hz : z ∈ spatialH) : 0 < w z := by
  have hy : 0 < z 2 := hz
  have hr (a : ℝ) : 0 < strandRadius a z := by
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (z 0 - a), sq_nonneg (z 1), sq_pos_of_pos hy]
  exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (Real.exp_pos _) hy) (hr _)) (hr _))
    (hW.2.2 z hz).1

theorem slice_norm_sq (m : SpatialPoint → PairValue) (y : ℝ) (ζ : ℂ) :
    ‖(m ![ζ.re, ζ.im, y] 0 : ℂ) - Complex.I * (m ![ζ.re, ζ.im, y] 1 : ℂ)‖ ^ 2 =
      ‖m ![ζ.re, ζ.im, y]‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, KerRealKCIntOffCone223.pair_norm_sq]
  simp
  <;> ring

theorem smul_sq (t : ℝ) (v : PairValue) : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem divide_sq (c : SpatialPoint → PairValue) (y : ℝ) (ζ : ℂ) :
    ‖heightDivide 1 c ![ζ.re, ζ.im, y]‖ ^ 2 = ‖c ![ζ.re, ζ.im, y]‖ ^ 2 / y ^ 2 := by
  simp [heightDivide, smul_sq, div_eq_mul_inv, mul_comm]

theorem disk_ratio (d : Data) (M : ℝ) (w : SpatialPoint → ℝ)
    (hW : WeightBound d.a M w) (a ρ y : ℝ) (hy : 0 < y) (hρy : ρ ≤ 5*y)
    (ζ ζ' : ℂ) (hζ : ζ ∈ Metric.ball (a : ℂ) ρ) (hζ' : ζ' ∈ Metric.ball (a : ℂ) ρ) :
    w ![ζ.re, ζ.im, y] ≤ (Real.exp (2*M)*202) * w ![ζ'.re, ζ'.im, y] := by
  have hd : ‖ζ - ζ'‖ < 2*ρ := by
    rw [← dist_eq_norm]
    have ht := dist_triangle ζ (a : ℂ) ζ'
    have h₁ : dist ζ (a : ℂ) < ρ := hζ
    have h₂ : dist (a : ℂ) ζ' < ρ := by simpa [dist_comm] using hζ'
    linarith
  have he : (ζ.re-ζ'.re)^2 + (ζ.im-ζ'.im)^2 = ‖ζ-ζ'‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hb : (ζ.re-ζ'.re)^2 + (ζ.im-ζ'.im)^2 ≤ (10:ℝ)^2*y^2 := by
    rw [he]
    have hn := norm_nonneg (ζ-ζ')
    have hx : ‖ζ-ζ'‖ ≤ 10*y := by linarith
    nlinarith
  have h := KerRealKCIntWeightRatio224.kci_weight_ratio224 d M 10 w hW
    ![ζ.re, ζ.im, y] ![ζ'.re, ζ'.im, y]
    (KerRealConjCutoffDbar217.mem_spatialH_triple _ _ _ hy)
    (KerRealConjCutoffDbar217.mem_spatialH_triple _ _ _ hy) (by simp) (by simpa using hb)
  norm_num at h ⊢
  exact h

theorem scale_integral (s : Set ℂ) (f : ℂ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal t * (∫⁻ ζ in s, ENNReal.ofReal (f ζ)) =
      ∫⁻ ζ in s, ENNReal.ofReal (t * f ζ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_mul ht]
end KerRealKCIntActualDisk227
