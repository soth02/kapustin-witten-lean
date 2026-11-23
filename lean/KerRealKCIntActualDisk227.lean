import DiskAdapters227
import KerRealKCIntWeightedDisk226
import KerRealKCIntHeightSlice226
import KerRealKCIntWeightRatio224
import KerRealKCIntOffCone223
import KerRealConjCutoffDbar217

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntActualDisk227
open MeasureTheory
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open scoped ENNReal ContDiff

theorem kci_actual_disk227 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ) (hW : WeightBound d.a M weight)
    (c m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (hhor : ∀ z ∈ spatialH,
      pairDerivative m 1 z 0 - pairDerivative m 0 z 1 = (weight z)⁻¹ * c z 0 ∧
      pairDerivative m 0 z 0 + pairDerivative m 1 z 1 = (weight z)⁻¹ * c z 1)
    (a0 ρ y : ℝ) (hy : 0 < y) (hρ : 0 < ρ) (hρy : ρ ≤ 5 * y) :
    (∫⁻ ζ in Metric.ball (a0 : ℂ) (ρ / 2),
        ENNReal.ofReal (‖weight ![ζ.re, ζ.im, y] • m ![ζ.re, ζ.im, y]‖ ^ 2 / y ^ 4)) ≤
      ENNReal.ofReal (800 * (Real.exp (2 * M) * 202) ^ 4) *
          (∫⁻ ζ in Metric.ball (a0 : ℂ) ρ,
            ENNReal.ofReal (‖heightDivide 1 c ![ζ.re, ζ.im, y]‖ ^ 2)) +
        ENNReal.ofReal (32 * (Real.exp (2 * M) * 202) ^ 4 * L ^ 2) *
          (∫⁻ ζ in Metric.ball (a0 : ℂ) ρ \ Metric.ball (a0 : ℂ) (ρ / 2),
            ENNReal.ofReal (‖weight ![ζ.re, ζ.im, y] • m ![ζ.re, ζ.im, y]‖ ^ 2 / y ^ 4)) := by
  let s : ℂ → SpatialPoint := fun ζ => ![ζ.re, ζ.im, y]
  let g : ℂ → ℂ := fun ζ => (m (s ζ) 0 : ℂ) - Complex.I * (m (s ζ) 1 : ℂ)
  let w : ℂ → ℝ := fun ζ => weight (s ζ)
  let Γ := Real.exp (2*M)*202
  let t := 1 / y^4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hwp : ∀ z ∈ spatialH, 0 < weight z := weight_pos d M weight hW
  have he := KerRealKCIntWeightedDisk226.kci_weighted_disk226
    η L hη h1 h0 hrange hd0 hL g
    (KerRealKCIntHeightSlice226.slice_contDiff226 m hm y hy)
    w (fun ζ => ‖c (s ζ)‖) a0 ρ Γ hρ (by dsimp [Γ]; positivity)
    (by intro ζ _; exact (hwp _ (KerRealConjCutoffDbar217.mem_spatialH_triple _ _ _ hy)).le)
    (by intro ζ hζ ζ' hζ'; exact disk_ratio d M weight hW a0 ρ y hy hρy ζ ζ' hζ hζ')
    (by intro ζ _; exact KerRealKCIntHeightSlice226.slice_dbar_bound226 m hm weight hwp c hhor y hy ζ)
  have hs (ζ : ℂ) : t * (w ζ ^ 2 * ‖g ζ‖ ^ 2) = ‖weight (s ζ) • m (s ζ)‖ ^ 2 / y^4 := by
    dsimp [w, g, s, t]
    rw [smul_sq, slice_norm_sq]
    ring
  have hscaled := mul_le_mul_left' he (ENNReal.ofReal t)
  rw [mul_add, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul ht] at hscaled
  rw [scale_integral _ _ t ht,
    scale_integral _ _ (t * (32*Γ^4*ρ^2)) (by positivity),
    scale_integral _ _ (t * (32*Γ^4*L^2)) (by positivity)] at hscaled
  simp_rw [hs] at hscaled
  have hρsq : ρ^2 ≤ 25*y^2 := by nlinarith [sq_nonneg (5*y-ρ)]
  have hf (ζ : ℂ) : t * (32*Γ^4*ρ^2) * ‖c (s ζ)‖^2 ≤
      (800*Γ^4) * ‖heightDivide 1 c (s ζ)‖^2 := by
    rw [divide_sq]
    dsimp [t]
    have hh := mul_le_mul_of_nonneg_right hρsq (by positivity : 0 ≤ 32*Γ^4*‖c (s ζ)‖^2)
    calc
      _ = (32*Γ^4*‖c (s ζ)‖^2*ρ^2) / y^4 := by ring
      _ ≤ (32*Γ^4*‖c (s ζ)‖^2*(25*y^2)) / y^4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [hh]
      _ = _ := by dsimp [s]; field_simp; ring
  have ha (ζ : ℂ) : t * (32*Γ^4*L^2) * (w ζ^2*‖g ζ‖^2) =
      (32*Γ^4*L^2) * (‖weight (s ζ) • m (s ζ)‖^2/y^4) := by
    rw [← hs]
    ring
  have hfi : (∫⁻ ζ in Metric.ball (a0 : ℂ) ρ,
      ENNReal.ofReal (t*(32*Γ^4*ρ^2)*‖c (s ζ)‖^2)) ≤
      ENNReal.ofReal (800*Γ^4) * (∫⁻ ζ in Metric.ball (a0 : ℂ) ρ,
        ENNReal.ofReal (‖heightDivide 1 c (s ζ)‖^2)) := by
    rw [scale_integral _ _ _ (by positivity)]
    apply setLIntegral_mono' measurableSet_ball
    intro ζ _
    exact ENNReal.ofReal_le_ofReal (hf ζ)
  simp_rw [ha] at hscaled
  rw [← scale_integral _ _ (32*Γ^4*L^2) (by positivity)] at hscaled
  exact hscaled.trans (add_le_add_right hfi _)

end KerRealKCIntActualDisk227
