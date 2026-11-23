import KerRealPompeiuBounds779
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Partial formalization of the Euclidean-disk route to A7.PompeiuZero.
The radius is the complex Euclidean norm, never the norm on SpatialPoint.
The differential convention is ∂ζ = (∂x - i ∂w)/2.
No closed PompeiuZero theorem is claimed in this preliminary source. -/
set_option autoImplicit false
noncomputable section

namespace KerRealStep5RowA7PompeiuZeroDisk789
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open MeasureTheory Set
open scoped ENNReal Topology

noncomputable def planeRadius (a : ℝ) (ζ : ℂ) : ℝ := ‖ζ - (a : ℂ)‖

theorem planeRadius_cartesian (a x w : ℝ) :
    planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) =
      Real.sqrt ((x - a) ^ 2 + w ^ 2) := by
  rw [planeRadius, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, pow_two]

theorem radius_sq_ne_zero (a x w : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0) :
    (x - a) ^ 2 + w ^ 2 ≠ 0 := by
  intro hs
  have hx : x - a = 0 := by nlinarith [sq_nonneg w, sq_nonneg (x - a)]
  have hw : w = 0 := by nlinarith [sq_nonneg w, sq_nonneg (x - a)]
  apply h
  apply Complex.ext <;> simp <;> linarith

theorem radius_hasDerivAt_x (a x w : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0) :
    HasDerivAt (fun s : ℝ => planeRadius a ((s : ℂ) + Complex.I * (w : ℂ)))
      ((x - a) / planeRadius a ((x : ℂ) + Complex.I * (w : ℂ))) x := by
  have hp : HasDerivAt (fun s : ℝ => (s - a) ^ 2 + w ^ 2) (2 * (x - a)) x := by
    convert (((hasDerivAt_id x).sub_const a).pow 2).add_const (w ^ 2) using 1 <;>
      simp only [id_eq] <;> ring
  have hs := hp.sqrt (radius_sq_ne_zero a x w h)
  simpa only [planeRadius_cartesian, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    using hs

theorem radius_hasDerivAt_w (a x w : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0) :
    HasDerivAt (fun s : ℝ => planeRadius a ((x : ℂ) + Complex.I * (s : ℂ)))
      (w / planeRadius a ((x : ℂ) + Complex.I * (w : ℂ))) w := by
  have hp : HasDerivAt (fun s : ℝ => (x - a) ^ 2 + s ^ 2) (2 * w) w := by
    convert ((hasDerivAt_id w).pow 2).const_add ((x - a) ^ 2) using 1 <;>
      simp only [id_eq] <;> ring
  have hs := hp.sqrt (radius_sq_ne_zero a x w h)
  simpa only [planeRadius_cartesian, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    using hs

/-- The first discriminator in the frozen plan. Both derivatives are real-variable
derivatives; the output is the standard complex Wirtinger combination. -/
theorem radius_wirtinger (a x w : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0) :
    (((deriv (fun s : ℝ => planeRadius a ((s : ℂ) + Complex.I * (w : ℂ))) x : ℝ) : ℂ) -
        Complex.I * ((deriv (fun s : ℝ => planeRadius a ((x : ℂ) + Complex.I * (s : ℂ))) w : ℝ) : ℂ)) / 2 =
      ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ)) /
        (2 * (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) : ℂ)) := by
  rw [(radius_hasDerivAt_x a x w h).deriv, (radius_hasDerivAt_w a x w h).deriv]
  push_cast
  ring

/-- Chain rule for a radial cutoff at fixed positive scale. -/
theorem cutoff_hasDerivAt_x (η : ℝ → ℝ) (η' a x w y : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0)
    (hη : HasDerivAt η η' (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) / y)) :
    HasDerivAt (fun s : ℝ => η (planeRadius a ((s : ℂ) + Complex.I * (w : ℂ)) / y))
      (η' * (((x - a) / planeRadius a ((x : ℂ) + Complex.I * (w : ℂ))) / y)) x :=
  hη.comp x ((radius_hasDerivAt_x a x w h).div_const y)

theorem cutoff_hasDerivAt_w (η : ℝ → ℝ) (η' a x w y : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0)
    (hη : HasDerivAt η η' (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) / y)) :
    HasDerivAt (fun s : ℝ => η (planeRadius a ((x : ℂ) + Complex.I * (s : ℂ)) / y))
      (η' * ((w / planeRadius a ((x : ℂ) + Complex.I * (w : ℂ))) / y)) w :=
  hη.comp w ((radius_hasDerivAt_w a x w h).div_const y)

theorem conjugate_displacement_ne_zero (a x w : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0) :
    (x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ) ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  apply h
  apply Complex.ext <;> simp at * <;> linarith

/-- Corrected cutoff-pole identity: there is no residual angular phase.
This is a pointwise identity away from the center, not a disk integral formula. -/
theorem cutoff_quotient_eq (η : ℝ → ℝ) (η' a x w y : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0)
    (hη : HasDerivAt η η' (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) / y)) :
    ((((deriv (fun s : ℝ => η (planeRadius a ((s : ℂ) + Complex.I * (w : ℂ)) / y)) x : ℝ) : ℂ) -
        Complex.I * ((deriv (fun s : ℝ => η (planeRadius a ((x : ℂ) + Complex.I * (s : ℂ)) / y)) w : ℝ) : ℂ)) / 2) /
        ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ)) =
      (η' : ℂ) / (2 * (y : ℂ) * (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) : ℂ)) := by
  have hr : planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) ≠ 0 :=
    norm_ne_zero_iff.mpr h
  have hc := conjugate_displacement_ne_zero a x w h
  rw [(cutoff_hasDerivAt_x η η' a x w y h hη).deriv,
    (cutoff_hasDerivAt_w η η' a x w y h hη).deriv]
  push_cast
  field_simp
  <;> ring

/-- The coefficient of b from the cutoff term is at most 4/y² on the
annulus r ≥ y/2. No Pi-norm disk or cancellation at a zero divisor is used. -/
theorem cutoff_coefficient_bound (η' a x w y : ℝ) (hy : 0 < y)
    (hr : y / 2 ≤ planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)))
    (hη : |η'| ≤ 4) :
    ‖(η' : ℂ) / (2 * (y : ℂ) * (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) : ℂ))‖ ≤
      4 / y ^ 2 := by
  have hrpos : 0 < planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) := by linarith
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    htwo, abs_of_pos hy, abs_of_pos hrpos]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hy)).mpr
  have h1 := mul_le_mul_of_nonneg_right hη (sq_nonneg y)
  have h2 := mul_nonneg hy.le (show 0 ≤ 2 * planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) - y by linarith)
  nlinarith

/-- The last height-integration step: a nonzero constant cannot be dominated
by an integrable function on the infinite half-line. This supplies no disk
estimate and does not assert that the needed majorant has been constructed. -/
theorem pair_eq_zero_of_integrable_majorant (u : PairValue) (G : ℝ → ℝ)
    (hG : IntegrableOn G (Ioi 0))
    (hbound : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ‖u‖ ^ 2 ≤ G y) : u = 0 := by
  have hc : Integrable (fun _ : ℝ => ‖u‖ ^ 2) (volume.restrict (Ioi 0)) :=
    hG.mono' aestronglyMeasurable_const (by simpa only [Real.norm_eq_abs, abs_sq] using hbound)
  rcases integrable_const_iff.mp hc with hu | hfinite
  · exact norm_eq_zero.mp (pow_eq_zero hu)
  · have hv : IsFiniteMeasure (volume.restrict (Ioi (0 : ℝ))) := hfinite
    have hlt := hv.measure_univ_lt_top
    simpa only [Measure.restrict_apply_univ, Real.volume_Ioi, lt_self_iff_false] using hlt

end KerRealStep5RowA7PompeiuZeroDisk789
