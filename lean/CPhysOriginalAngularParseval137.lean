import CPhysOriginalAngularFourier139
import CPhysPeriodicFrameParseval135
import CPhysSourceValueSmooth114

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff Matrix
namespace CPhysOriginalAngularParseval137

/-- Smoothness already follows from the literal slice-core coefficient supplier. -/
theorem source_coordinate_contDiff
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (k : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : KWA3StaticSlices.SpatialPoint => KWCPhys363.sourceValue v q k) := by
  have heq : (fun q : KWA3StaticSlices.SpatialPoint => KWCPhys363.sourceValue v q k) =
      fun q => KWCSliceJets.sliceCoefficient v q
        ((KWCPhys363.Islot (KWCPhys363.slot k)).1,
          (KWCPhys363.Islot (KWCPhys363.slot k)).2, KWCPhys363.fibre k) :=
    funext fun q => CPhysSourceValueSmooth114.sourceValue_eq_sliceCoefficient v q k
  rw [heq]
  exact (KWCSliceJets.sliceCoefficient_core v hv _).1

theorem spatialPoint_contDiff (r : ℝ) (h : KWCPhys363.Height) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (KWCPhys363.spatialPoint r h) := by
  unfold KWCPhys363.spatialPoint
  apply ContDiff.const_smul
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa [KWCPhys363.spherePoint] using
      (contDiff_const (c := KWCPhys363.s (h : ℝ))).mul Real.contDiff_cos
  · simpa [KWCPhys363.spherePoint] using
      (contDiff_const (c := KWCPhys363.s (h : ℝ))).mul Real.contDiff_sin
  · simpa [KWCPhys363.spherePoint] using
      (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : ℝ => (h : ℝ)))

theorem chart_coordinate_contDiff
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) (k : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun φ => Real.exp (t / 2) *
      KWCPhys363.sourceValue v (KWCPhys363.spatialPoint (Real.exp t) h φ) k) :=
  (contDiff_const (c := Real.exp (t / 2))).mul
    ((source_coordinate_contDiff v hv k).comp
      (spatialPoint_contDiff (Real.exp t) h))

theorem chart_coordinate_periodic
    (v : KWA3StaticSlices.SliceCorrection)
    (t : ℝ) (h : KWCPhys363.Height) (k : Fin 24) :
    Function.Periodic (fun φ => Real.exp (t / 2) *
      KWCPhys363.sourceValue v (KWCPhys363.spatialPoint (Real.exp t) h φ) k)
      (2 * Real.pi) := by
  intro φ
  simp [KWCPhys363.spatialPoint, KWCPhys363.spherePoint]

/-- A periodic scalar function has a periodic totalized derivative. No new analytic guard. -/
theorem periodic_deriv_of_differentiable (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := by
  intro φ
  have hd := (hf (φ + 2 * Real.pi)).hasDerivAt.comp φ
    ((hasDerivAt_id φ).add_const (2 * Real.pi))
  have heq : (fun α => f (α + 2 * Real.pi)) = f := funext hp
  simp only [Function.comp_def, id_eq, mul_one] at hd
  rw [heq] at hd
  simpa using hd.deriv.symm

theorem original_angular_parseval
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) :
    let F : Fin 24 → ℝ → ℝ := fun k φ =>
      Real.exp (t / 2) *
        KWCPhys363.sourceValue v (KWCPhys363.spatialPoint (Real.exp t) h φ) k
    (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
      (KWCPhys363.angular n (KWCPhys363.prof v n t) (h : ℝ)))) =
      ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∑ k : Fin 24, ENNReal.ofReal ((deriv (F k) φ) ^ 2) := by
  intro F
  let f : ℝ → KWCPhys363.C24 := fun φ k => ((deriv (F k) φ : ℝ) : ℂ)
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    exact Complex.continuous_ofReal.comp
      ((chart_coordinate_contDiff v hv t h k).continuous_deriv (by simp))
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro φ
    funext k
    exact congrArg (fun x : ℝ => (x : ℂ))
      (periodic_deriv_of_differentiable (F k)
        ((chart_coordinate_contDiff v hv t h k).differentiable (by simp))
        (chart_coordinate_periodic v t h k) φ)
  have hpar := CPhysPeriodicFrameParseval135.periodic_frame_parseval f hf hp
  have hcoeff (n : ℤ) :
      KWCPhys363.angular n (KWCPhys363.prof v n t) (h : ℝ) =
        fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), KWCPhys363.phase (-n) φ *
            KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k) :=
    CPhysOriginalAngularFourier139.original_angular_fourier v hv n t h
  simp_rw [hcoeff]
  rw [hpar]
  apply lintegral_congr
  intro φ
  rw [KWCPhys363.square,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end CPhysOriginalAngularParseval137
