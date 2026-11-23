import CPhysOriginalFourierAngularConsumer521
import CPhysCartesianFourierInterchange065
import CPhysSourceValueSmooth114

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix
namespace CPhysOriginalAngularFourier139

theorem spatialPoint_hasDerivAt (r : ℝ) (h : KWCPhys363.Height) (φ : ℝ) :
    HasDerivAt (KWCPhys363.spatialPoint r h)
      (r • ![-KWCPhys363.s (h : ℝ) * Real.sin φ,
        KWCPhys363.s (h : ℝ) * Real.cos φ, 0]) φ := by
  apply HasDerivAt.const_smul
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [KWCPhys363.spherePoint, KWCPhys363.s, KWCPhys363.p] using
      (Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1 - (h : ℝ)^2))
  · simpa [KWCPhys363.spherePoint, KWCPhys363.s, KWCPhys363.p] using
      (Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1 - (h : ℝ)^2))
  · simpa [KWCPhys363.spherePoint] using (hasDerivAt_const φ (h : ℝ))

theorem source_azimuth_differentiable
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) (i : Fin 24) :
    Differentiable ℝ (fun φ =>
      KWCPhys363.sourceValue v (KWCPhys363.spatialPoint (Real.exp t) h φ) i) := by
  intro φ
  exact ((CPhysSourceValueSmooth114.sourceValue_differentiable v hv i)
    (KWCPhys363.spatialPoint (Real.exp t) h φ)).comp φ
      (spatialPoint_hasDerivAt (Real.exp t) h φ).differentiableAt

theorem rotated_spherePoint (h : KWCPhys363.Height) (φ β : ℝ) :
    (![Real.cos φ * KWCPhys363.spherePoint h β 0 -
         Real.sin φ * KWCPhys363.spherePoint h β 1,
       Real.sin φ * KWCPhys363.spherePoint h β 0 +
         Real.cos φ * KWCPhys363.spherePoint h β 1,
       KWCPhys363.spherePoint h β 2] : KWCPhys363.Cartesian) =
      KWCPhys363.spherePoint h (φ + β) := by
  ext i
  fin_cases i <;> simp [KWCPhys363.spherePoint, Real.cos_add, Real.sin_add] <;> ring

theorem kernel_direction_eq
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (n : ℤ) (t : ℝ) (h : KWCPhys363.Height) (φ : ℝ) :
    let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 := fun z α k =>
      KWCPhys363.phase (-n) α * KWCPhys363.mv (KWCPhys363.Uinv α)
        (fun i => (KWCPhys363.sourceValue v
          ((Real.exp t) • ![Real.cos α * z 0 - Real.sin α * z 1,
            Real.sin α * z 0 + Real.cos α * z 1, z 2]) i : ℂ)) k
    fderiv ℝ (fun z => K z φ) (KWCPhys363.spherePoint h 0)
        ![0, KWCPhys363.s (h : ℝ), 0] =
      fun k => KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
        (fun i => ((deriv (fun α => KWCPhys363.sourceValue v
          (KWCPhys363.spatialPoint (Real.exp t) h α) i) φ : ℝ) : ℂ)) k := by
  intro K
  have hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K) :=
    CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff v hv n t
  have hfix := hK.comp (contDiff_id.prodMk (contDiff_const (c := φ)))
  have hd := ((hfix.differentiable (by simp))
    (KWCPhys363.spherePoint h 0)).hasFDerivAt.comp_hasDerivAt 0
      (CPhysOriginalFourierAngularConsumer521.spherePoint_hasDerivAt_zero h)
  have hs (i : Fin 24) : HasDerivAt
      (fun β => KWCPhys363.sourceValue v
        (KWCPhys363.spatialPoint (Real.exp t) h (φ + β)) i)
      (deriv (fun α => KWCPhys363.sourceValue v
        (KWCPhys363.spatialPoint (Real.exp t) h α) i) φ) 0 := by
    have hsource : HasDerivAt
        (fun α => KWCPhys363.sourceValue v
          (KWCPhys363.spatialPoint (Real.exp t) h α) i)
        (deriv (fun α => KWCPhys363.sourceValue v
          (KWCPhys363.spatialPoint (Real.exp t) h α) i) φ) (φ + 0) := by
      simpa using ((source_azimuth_differentiable v hv t h i) φ).hasDerivAt
    simpa using hsource.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add φ)
  have ht : HasDerivAt (fun β => K (KWCPhys363.spherePoint h β) φ)
      (fun k => KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
        (fun i => ((deriv (fun α => KWCPhys363.sourceValue v
          (KWCPhys363.spatialPoint (Real.exp t) h α) i) φ : ℝ) : ℂ)) k) 0 := by
    have heq : (fun β => K (KWCPhys363.spherePoint h β) φ) =
        fun β k => KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
          (fun i => (KWCPhys363.sourceValue v
            (KWCPhys363.spatialPoint (Real.exp t) h (φ + β)) i : ℂ)) k := by
      funext β k
      dsimp [K]
      rw [rotated_spherePoint]
      rfl
    rw [heq, hasDerivAt_pi]
    intro k
    apply HasDerivAt.const_mul
    unfold KWCPhys363.mv
    apply HasDerivAt.sum
    intro i _
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hs i)).const_mul _
  exact hd.unique ht

theorem original_angular_fourier
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (n : ℤ) (t : ℝ) (h : KWCPhys363.Height) :
    let F : Fin 24 → ℝ → ℝ := fun k φ =>
      Real.exp (t / 2) *
        KWCPhys363.sourceValue v (KWCPhys363.spatialPoint (Real.exp t) h φ) k
    KWCPhys363.angular n (KWCPhys363.prof v n t) (h : ℝ) =
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWCPhys363.phase (-n) φ *
            KWCPhys363.mv (KWCPhys363.Uinv φ)
              (fun i : Fin 24 => ((deriv (F i) φ : ℝ) : ℂ)) k)) := by
  intro F
  let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 := fun z α k =>
    KWCPhys363.phase (-n) α * KWCPhys363.mv (KWCPhys363.Uinv α)
      (fun i => (KWCPhys363.sourceValue v
        ((Real.exp t) • ![Real.cos α * z 0 - Real.sin α * z 1,
          Real.sin α * z 0 + Real.cos α * z 1, z 2]) i : ℂ)) k
  let z0 := KWCPhys363.spherePoint h 0
  let w : KWCPhys363.Cartesian := ![0, KWCPhys363.s (h : ℝ), 0]
  let D : KWCPhys363.Cartesian × ℝ →
      (KWCPhys363.Cartesian →L[ℝ] KWCPhys363.C24) :=
    fun za => fderiv ℝ (fun z => K z za.2) za.1
  have hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K) :=
    CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff v hv n t
  have haux : ContDiff ℝ (∞ : WithTop ℕ∞)
      (Function.uncurry (fun za : KWCPhys363.Cartesian × ℝ =>
        fun z : KWCPhys363.Cartesian => K z za.2)) :=
    hK.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hD : Continuous D := Continuous.fderiv haux continuous_fst (by simp)
  have hDI : IntervalIntegrable (fun α => D (z0, α)) volume 0 (2 * Real.pi) :=
    (hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hQI : IntervalIntegrable (fun α => D (z0, α) w) volume 0 (2 * Real.pi) :=
    ((hD.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const).intervalIntegrable _ _
  have hd := (CPhysCartesianFourierInterchange065.fourier_integral_hasFDerivAt
    v hv n t z0).const_smul
      ((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ)
  rw [CPhysOriginalFourierAngularConsumer521.full_original_telescope v hv n t h]
  rw [hd.fderiv]
  change (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
    (∫ α in (0 : ℝ)..(2 * Real.pi), D (z0, α))) w = _
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.intervalIntegral_apply hDI]
  ext k
  have hproj := (ContinuousLinearMap.proj k : KWCPhys363.C24 →L[ℝ] ℂ).intervalIntegral_comp_comm hQI
  change (∫ α in (0 : ℝ)..(2 * Real.pi), (D (z0, α) w) k) =
    (∫ α in (0 : ℝ)..(2 * Real.pi), D (z0, α) w) k at hproj
  change ((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) *
    (∫ α in (0 : ℝ)..(2 * Real.pi), D (z0, α) w) k = _
  rw [← hproj]
  have hpoint (φ : ℝ) :
      KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
        (fun i : Fin 24 => ((deriv (F i) φ : ℝ) : ℂ)) k =
      (Real.exp (t / 2) : ℂ) * (D (z0, φ) w) k := by
    rw [show D (z0, φ) w = _ from kernel_direction_eq v hv n t h φ]
    have hf (i : Fin 24) : deriv (F i) φ = Real.exp (t / 2) *
        deriv (fun α => KWCPhys363.sourceValue v
          (KWCPhys363.spatialPoint (Real.exp t) h α) i) φ :=
      (((source_azimuth_differentiable v hv t h i) φ).hasDerivAt.const_mul (Real.exp (t / 2))).deriv
    simp only [hf, Complex.ofReal_mul, KWCPhys363.mv]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [intervalIntegral.integral_congr (fun φ _ => hpoint φ)]
  rw [intervalIntegral.integral_const_mul]
  simp only [Complex.ofReal_mul]
  ring
end CPhysOriginalAngularFourier139
