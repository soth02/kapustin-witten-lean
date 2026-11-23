import KerRealCauchyTransformRightInverse849
import KerRealRadialCutoffSmooth218
import Majorant218
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealStrandPointEvaluation218
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open KerRealStep5RowA7PompeiuZeroDisk789 MeasureTheory
open scoped ContDiff

theorem pair_norm218 (u : PairValue) :
    ‖(u 0 : ℂ) + Complex.I * (u 1 : ℂ)‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, PiLp.norm_sq_eq_of_L2]
  simp [Complex.normSq_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, pow_two]

theorem slice_smooth218 (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℂ => b ![z.re, z.im, y]) := by
  apply contDiffOn_univ.mp
  apply hb.comp
  · apply ContDiff.contDiffOn
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · simpa using Complex.reCLM.contDiff
    · simpa using Complex.imCLM.contDiff
    · simpa using (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : ℂ => y))
  · intro z _
    simpa [spatialH] using hy

theorem encoding_smooth218 (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : ℂ => (b ![z.re, z.im, y] 0 : ℂ) + Complex.I * (b ![z.re, z.im, y] 1 : ℂ)) := by
  have h := slice_smooth218 b hb y hy
  have h0 := (EuclideanSpace.proj (0 : Fin 2)).contDiff.comp h
  have h1 := (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp h
  exact (Complex.ofRealCLM.contDiff.comp h0).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1))

theorem cutoff_supported218 (η : ℝ → ℝ)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (b : SpatialPoint → PairValue) (a y : ℝ) (hy : 0 < y) :
    ∀ z : ℂ, |a| + y + 1 ≤ ‖z‖ →
      (starRingEnd ℂ) ((η (planeRadius a z / y) : ℂ) *
        ((b ![z.re, z.im, y] 0 : ℂ) + Complex.I * (b ![z.re, z.im, y] 1 : ℂ))) = 0 := by
  intro z hz
  have ht : 1 ≤ planeRadius a z / y := by
    apply (le_div_iff₀ hy).mpr
    have hn := norm_sub_norm_le z (a : ℂ)
    have ha : ‖(a : ℂ)‖ = |a| := by simp
    rw [ha] at hn
    dsimp [planeRadius]
    linarith
  simp [h0 _ ht]

end KerRealStrandPointEvaluation218
