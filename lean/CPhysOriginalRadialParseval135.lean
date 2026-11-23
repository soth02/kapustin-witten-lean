import CPhysOriginalShiftedRadialFourier139
import CPhysPeriodicFrameParseval135
import CPhysSourceValueSmooth114

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff
namespace CPhysOriginalRadialParseval135

/-- Global source smoothness is inherited, not assumed in the Parseval export. -/
theorem source_contDiff
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (k : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => KWCPhys363.sourceValue v z k) := by
  have heq : (fun z => KWCPhys363.sourceValue v z k) =
      fun z => KWCSliceJets.sliceCoefficient v z
        ((KWCPhys363.Islot (KWCPhys363.slot k)).1,
          (KWCPhys363.Islot (KWCPhys363.slot k)).2, KWCPhys363.fibre k) :=
    funext fun z => CPhysSourceValueSmooth114.sourceValue_eq_sliceCoefficient v z k
  rw [heq]
  exact (KWCSliceJets.sliceCoefficient_core v hv _).1

theorem spatialPoint_continuous (t : ℝ) (h : KWCPhys363.Height) :
    Continuous (fun φ => KWCPhys363.spatialPoint (Real.exp t) h φ) := by
  apply continuous_pi
  intro i
  fin_cases i
  · simpa [KWCPhys363.spatialPoint, KWCPhys363.spherePoint] using
      continuous_const.mul (continuous_const.mul Real.continuous_cos)
  · simpa [KWCPhys363.spatialPoint, KWCPhys363.spherePoint] using
      continuous_const.mul (continuous_const.mul Real.continuous_sin)
  · simpa [KWCPhys363.spatialPoint, KWCPhys363.spherePoint] using
      (continuous_const : Continuous (fun _ : ℝ => Real.exp t * (h : ℝ)))

theorem spatialPoint_periodic (t : ℝ) (h : KWCPhys363.Height) :
    Function.Periodic (fun φ => KWCPhys363.spatialPoint (Real.exp t) h φ)
      (2 * Real.pi) := by
  intro φ
  simp only [KWCPhys363.spatialPoint, KWCPhys363.spherePoint,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Pure real chain rule, retaining the physical half shift, with no height derivative. -/
theorem shifted_chart_deriv
    (f : KWCPhys363.Cartesian → ℝ) (hf : Differentiable ℝ f)
    (t : ℝ) (h : KWCPhys363.Height) (φ : ℝ) :
    deriv (fun u : ℝ => Real.exp (u / 2) *
      f (KWCPhys363.spatialPoint (Real.exp u) h φ)) t -
      Real.exp (t / 2) * f (KWCPhys363.spatialPoint (Real.exp t) h φ) / 2 =
    Real.exp (t / 2) * fderiv ℝ f
      (KWCPhys363.spatialPoint (Real.exp t) h φ)
      (KWCPhys363.spatialPoint (Real.exp t) h φ) := by
  have hcurve : HasDerivAt (fun u : ℝ => KWCPhys363.spatialPoint (Real.exp u) h φ)
      (KWCPhys363.spatialPoint (Real.exp t) h φ) t :=
    (Real.hasDerivAt_exp t).smul_const (KWCPhys363.spherePoint h φ)
  have hcomp := (hf (KWCPhys363.spatialPoint (Real.exp t) h φ)).hasFDerivAt.comp_hasDerivAt
    t hcurve
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (t / 2) * (1 / 2)) t :=
    ((hasDerivAt_id' t).div_const 2).exp
  have hd := (hexp.mul hcomp).deriv
  simp only [Function.comp_def] at hd
  rw [hd]
  ring

theorem original_shifted_radial_parseval
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) :
    let F : Fin 24 → ℝ → ℝ → ℝ := fun k u φ =>
      Real.exp (u / 2) *
        KWCPhys363.sourceValue v (KWCPhys363.spatialPoint (Real.exp u) h φ) k
    (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
      (KWCPhys363.radialDeriv v n t (h : ℝ) -
        (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ)))) =
      ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∑ k : Fin 24, ENNReal.ofReal
          ((deriv (fun u : ℝ => F k u φ) t - F k t φ / 2) ^ 2) := by
  intro F
  let x : ℝ → KWCPhys363.Cartesian := fun φ => KWCPhys363.spatialPoint (Real.exp t) h φ
  let e : ℝ → KWCPhys363.C24 := fun φ k =>
    (Real.exp (t / 2) * fderiv ℝ (fun z => KWCPhys363.sourceValue v z k)
      (x φ) (x φ) : ℝ)
  have hx : Continuous x := spatialPoint_continuous t h
  have he : Continuous e := by
    apply continuous_pi
    intro k
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (((source_contDiff v hv k).continuous_fderiv_apply
        (by simp)).comp (hx.prodMk hx)))
  have hp : Function.Periodic e (2 * Real.pi) := by
    intro φ
    funext k
    simp only [e, x, spatialPoint_periodic t h φ]
  have hpar := CPhysPeriodicFrameParseval135.periodic_frame_parseval e he hp
  have hcoeff (n : ℤ) :
      KWCPhys363.radialDeriv v n t (h : ℝ) -
        (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ) =
      (fun k => (KWCPhys363.fourierNormalization : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), KWCPhys363.phase (-n) φ *
          KWCPhys363.mv (KWCPhys363.Uinv φ) (e φ) k) := by
    simpa only [e, x, Complex.ofReal_mul] using
      CPhysOriginalShiftedRadialFourier139.original_shifted_radial_fourier v hv n t h
  have hleft :
      (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
        (KWCPhys363.radialDeriv v n t (h : ℝ) -
          (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ)))) =
      (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
    (fun k => (KWCPhys363.fourierNormalization : ℂ) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), KWCPhys363.phase (-n) φ *
        KWCPhys363.mv (KWCPhys363.Uinv φ) (e φ) k))) := by
    apply tsum_congr
    intro n
    rw [hcoeff n]
  rw [hleft, hpar]
  apply lintegral_congr
  intro φ
  rw [KWCPhys363.square, ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [show deriv (fun u : ℝ => F k u φ) t - F k t φ / 2 =
      Real.exp (t / 2) * fderiv ℝ (fun z => KWCPhys363.sourceValue v z k)
        (x φ) (x φ) from shifted_chart_deriv _
          (CPhysSourceValueSmooth114.sourceValue_differentiable v hv k) t h φ]
  simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
end CPhysOriginalRadialParseval135
