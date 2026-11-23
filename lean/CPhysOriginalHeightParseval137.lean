import CPhysOriginalHeightFourier137
import CPhysHeightChartUnchanged567
import CPhysPeriodicFrameParseval135
import CPhysSourceValueSmooth114

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Matrix
namespace CPhysOriginalHeightParseval137
theorem original_height_parseval
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) (hh : (h : ℝ) < 1) :
    let F : Fin 24 → ℝ → ℝ → ℝ := fun k u φ =>
      Real.exp (t / 2) *
        KWCPhys363.sourceValue v
          ((Real.exp t) •
            (![Real.sqrt (1 - u ^ 2) * Real.cos φ,
              Real.sqrt (1 - u ^ 2) * Real.sin φ, u] : KWCPhys363.Cartesian)) k
    (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
      (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ)))) =
      ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∑ k : Fin 24, ENNReal.ofReal
          ((deriv (fun u : ℝ => F k u φ) (h : ℝ)) ^ 2) := by
  intro F
  let z : ℝ → KWCPhys363.Cartesian := fun φ => Real.exp t •
    ![Real.sqrt (1 - (h : ℝ) ^ 2) * Real.cos φ,
      Real.sqrt (1 - (h : ℝ) ^ 2) * Real.sin φ, (h : ℝ)]
  let w : ℝ → KWCPhys363.Cartesian := fun φ => Real.exp t •
    ![-(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.cos φ,
      -(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.sin φ, 1]
  let f : ℝ → KWCPhys363.C24 := fun φ k =>
    ((deriv (fun u : ℝ => F k u φ) (h : ℝ) : ℝ) : ℂ)
  have hd (φ : ℝ) (k : Fin 24) : HasDerivAt
      (fun u : ℝ => F k u φ)
      (Real.exp (t / 2) *
        fderiv ℝ (fun q : KWCPhys363.Cartesian => KWCPhys363.sourceValue v q k)
          (z φ) (w φ)) (h : ℝ) :=
    CPhysHeightChartUnchanged567.unchanged_height_chart v hv t h hh φ k
  have hbridge (φ : ℝ) (k : Fin 24) :
      deriv (fun u : ℝ => (F k u φ : ℂ)) (h : ℝ) = f φ k := by
    rw [(hd φ k).ofReal_comp.deriv]
    exact congrArg (fun x : ℝ => (x : ℂ)) (hd φ k).deriv.symm
  have hz : Continuous z := by
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp [z] <;> fun_prop
  have hw : Continuous w := by
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp [w] <;> fun_prop
  have hs (k : Fin 24) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : KWCPhys363.Cartesian => KWCPhys363.sourceValue v q k) := by
    have he : (fun q : KWCPhys363.Cartesian => KWCPhys363.sourceValue v q k) =
        fun q => KWCSliceJets.sliceCoefficient v q
          ((KWCPhys363.Islot (KWCPhys363.slot k)).1,
            (KWCPhys363.Islot (KWCPhys363.slot k)).2, KWCPhys363.fibre k) :=
      funext fun q => CPhysSourceValueSmooth114.sourceValue_eq_sliceCoefficient v q k
    rw [he]
    exact (KWCSliceJets.sliceCoefficient_core v hv _).1
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    have hc : Continuous (fun φ => Real.exp (t / 2) *
        fderiv ℝ (fun q : KWCPhys363.Cartesian => KWCPhys363.sourceValue v q k)
          (z φ) (w φ)) :=
      continuous_const.mul (((hs k).continuous_fderiv (by simp)).comp hz |>.clm_apply hw)
    have he : (fun φ => f φ k) = fun φ => ((Real.exp (t / 2) *
        fderiv ℝ (fun q : KWCPhys363.Cartesian => KWCPhys363.sourceValue v q k)
          (z φ) (w φ) : ℝ) : ℂ) := by
      funext φ
      exact congrArg (fun x : ℝ => (x : ℂ)) (hd φ k).deriv
    rw [he]
    exact Complex.continuous_ofReal.comp hc
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro φ
    funext k
    have he : (fun u : ℝ => F k u (φ + 2 * Real.pi)) = fun u : ℝ => F k u φ := by
      funext u
      simp only [F, Real.cos_add_two_pi, Real.sin_add_two_pi]
    change ((deriv (fun u : ℝ => F k u (φ + 2 * Real.pi)) (h : ℝ) : ℝ) : ℂ) = _
    rw [he]
  have hcoef (n : ℤ) : KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ) =
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), KWCPhys363.phase (-n) φ *
          KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k)) := by
    have hc := CPhysOriginalHeightFourier137.original_height_fourier v hv n t h hh
    change KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ) =
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), KWCPhys363.phase (-n) φ *
          KWCPhys363.mv (KWCPhys363.Uinv φ)
            (fun i : Fin 24 => deriv (fun u : ℝ => (F i u φ : ℂ)) (h : ℝ)) k)) at hc
    simp_rw [hbridge] at hc
    exact hc
  simp_rw [hcoef]
  rw [CPhysPeriodicFrameParseval135.periodic_frame_parseval f hf hp]
  apply lintegral_congr
  intro φ
  rw [KWCPhys363.square, ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
end CPhysOriginalHeightParseval137
