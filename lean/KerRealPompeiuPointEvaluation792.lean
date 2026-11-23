import KerRealPompeiuPointEvaluationStatement792
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Real C¹ Green identity in logarithmic polar coordinates.
This is an annulus identity, not the missing center-value disk formula. -/
set_option autoImplicit false
noncomputable section
namespace KerRealPompeiuPointEvaluation792
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open MeasureTheory Set
open scoped ContDiff ComplexOrder

theorem plane_pair_contDiff (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => b ![ζ.re, ζ.im, y]) := by
  have hι : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ζ : ℂ => (![ζ.re, ζ.im, y] : SpatialPoint)) := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · simpa using Complex.reCLM.contDiff
    · simpa using Complex.imCLM.contDiff
    · simpa using (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : ℂ => y))
  apply contDiff_iff_contDiffAt.mpr
  intro ζ
  have hH : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  have hz : (![ζ.re, ζ.im, y] : SpatialPoint) ∈ spatialH := by simpa [spatialH] using hy
  exact (hb.contDiffAt (hH.mem_nhds hz)).comp ζ hι.contDiffAt

theorem plane_complex_contDiff (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ =>
      (b ![ζ.re, ζ.im, y] 0 : ℂ) + Complex.I * (b ![ζ.re, ζ.im, y] 1 : ℂ)) := by
  have hp := plane_pair_contDiff b hb y hy
  have h0 := Complex.ofRealCLM.contDiff.comp ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).contDiff.comp hp)
  have h1 := Complex.ofRealCLM.contDiff.comp ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).contDiff.comp hp)
  exact h0.add (contDiff_const.mul h1)

/-- Green's identity on a logarithmic annulus. The horizontal boundary terms
cancel by exp's exact 2πi periodicity; no complex differentiability of f is
assumed. The fderiv expression is retained to expose the remaining source
translation and disk-limit obligations. -/
theorem log_annulus_green (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (c : ℂ) (a b : ℝ) :
    Complex.I • (∫ θ : ℝ in (0)..(2 * Real.pi), f (c + Complex.exp ((b : ℂ) + θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in (0)..(2 * Real.pi), f (c + Complex.exp ((a : ℂ) + θ * Complex.I))) =
    ∫ s : ℝ in a..b, ∫ θ : ℝ in (0)..(2 * Real.pi),
      Complex.I • fderiv ℝ (fun z : ℂ => f (c + Complex.exp z)) ((s : ℂ) + θ * Complex.I) 1 -
        fderiv ℝ (fun z : ℂ => f (c + Complex.exp z)) ((s : ℂ) + θ * Complex.I) Complex.I := by
  let F : ℂ → ℂ := fun z => f (c + Complex.exp z)
  have hF : ContDiff ℝ 1 F :=
    hf.comp (contDiff_const.add (Complex.contDiff_exp : ContDiff ℝ 1 Complex.exp))
  have h1 : Continuous (fun z : ℂ => fderiv ℝ F z (1 : ℂ)) :=
    (hF.continuous_fderiv le_rfl).clm_apply continuous_const
  have hI : Continuous (fun z : ℂ => fderiv ℝ F z Complex.I) :=
    (hF.continuous_fderiv le_rfl).clm_apply continuous_const
  have hi : IntegrableOn (fun z : ℂ => Complex.I • fderiv ℝ F z 1 - fderiv ℝ F z Complex.I)
      ((uIcc a b) ×ℂ (uIcc (0 : ℝ) (2 * Real.pi))) :=
    ((h1.const_smul Complex.I).sub hI).continuousOn.integrableOn_compact
      (isCompact_uIcc.reProdIm isCompact_uIcc)
  have h := Complex.integral_boundary_rect_of_differentiableOn_real F
    ⟨a, 0⟩ ⟨b, 2 * Real.pi⟩ (hF.differentiable le_rfl).differentiableOn hi
  simpa [F, Complex.exp_periodic _, sub_eq_zero] using h

end KerRealPompeiuPointEvaluation792
