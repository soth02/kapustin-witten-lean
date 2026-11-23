import CPhysOriginalFourierHeightDerivative094
import CPhysCartesianFourierInterchange065
import CPhysSourceValueSmooth114

set_option autoImplicit false
open MeasureTheory
open scoped Matrix
namespace CPhysOriginalHeightFourier137
theorem kernel_swapped_contDiff
    (K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24)
    (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry K)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (fun a : ℝ => fun q : KWCPhys363.Cartesian => K q a)) := by
  let swap : ℝ × KWCPhys363.Cartesian → KWCPhys363.Cartesian × ℝ :=
    fun aq => (aq.2, aq.1)
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) swap :=
    (contDiff_snd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun aq : ℝ × KWCPhys363.Cartesian => aq.2)).prodMk contDiff_fst
  exact hK.comp hs

theorem kernel_derivative_continuous
    (K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24)
    (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry K))
    (x : KWCPhys363.Cartesian) :
    Continuous (fun a : ℝ => fderiv ℝ (fun q => K q a) x) := by
  have hc := kernel_swapped_contDiff K hK
  exact Continuous.fderiv hc
    (continuous_const : Continuous (fun _ : ℝ => x)) (by simp)

theorem original_height_fourier
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (n : ℤ) (t : ℝ) (h : KWCPhys363.Height) (hh : (h : ℝ) < 1) :
    let F : Fin 24 → ℝ → ℝ → ℝ := fun k u φ =>
      Real.exp (t / 2) *
        KWCPhys363.sourceValue v
          ((Real.exp t) •
            (![Real.sqrt (1 - u ^ 2) * Real.cos φ,
              Real.sqrt (1 - u ^ 2) * Real.sin φ, u] : KWCPhys363.Cartesian)) k
    KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ) =
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWCPhys363.phase (-n) φ *
            KWCPhys363.mv (KWCPhys363.Uinv φ)
              (fun i : Fin 24 => (deriv (fun u : ℝ => F i u φ) (h : ℝ) : ℂ)) k)) := by
  intro F
  let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 := fun z φ k =>
    KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
      (fun i => (KWCPhys363.sourceValue v
        ((Real.exp 0) • ![Real.cos φ * z 0 - Real.sin φ * z 1,
          Real.sin φ * z 0 + Real.cos φ * z 1, z 2]) i : ℂ)) k
  let z : ℝ → KWCPhys363.Cartesian := fun u =>
    Real.exp t • ![Real.sqrt (1 - u ^ 2), 0, u]
  let x : KWCPhys363.Cartesian := Real.exp t • KWCPhys363.spherePoint h 0
  let w : KWCPhys363.Cartesian :=
    Real.exp t • ![-(h : ℝ) / KWCPhys363.s (h : ℝ), 0, 1]
  let S : Fin 24 → ℝ → ℝ → ℝ := fun i u φ =>
    KWCPhys363.sourceValue v
      (Real.exp t • ![Real.sqrt (1 - u ^ 2) * Real.cos φ,
        Real.sqrt (1 - u ^ 2) * Real.sin φ, u]) i
  have hz : HasDerivAt z w (h : ℝ) :=
    (CPhysOriginalFourierHeightDerivative094.chart_hasDerivAt
      (h : ℝ) h.2.1 hh).const_smul (Real.exp t)
  have hx : x = z (h : ℝ) := by
    simp only [x, z, KWCPhys363.spherePoint]
    congr 1
    ext i
    fin_cases i <;> simp
  have hrot (φ u : ℝ) :
      (Real.exp 0) • (![Real.cos φ * z u 0 - Real.sin φ * z u 1,
        Real.sin φ * z u 0 + Real.cos φ * z u 1, z u 2] : KWCPhys363.Cartesian) =
      Real.exp t • ![Real.sqrt (1 - u ^ 2) * Real.cos φ,
        Real.sqrt (1 - u ^ 2) * Real.sin φ, u] := by
    ext i
    fin_cases i <;> simp [z] <;> ring
  have hRd (φ : ℝ) : Differentiable ℝ
      (fun q : KWCPhys363.Cartesian =>
        (Real.exp 0) • (![Real.cos φ * q 0 - Real.sin φ * q 1,
          Real.sin φ * q 0 + Real.cos φ * q 1, q 2] : KWCPhys363.Cartesian)) :=
    ((CPhysCartesianFourierIntegrand065.rotation_contDiff.comp
      (contDiff_id.prodMk contDiff_const)).const_smul (Real.exp 0)).differentiable (by simp)
  have hSd (φ : ℝ) (i : Fin 24) :
      DifferentiableAt ℝ (fun u => S i u φ) (h : ℝ) := by
    have hd := (CPhysSourceValueSmooth114.sourceValue_differentiable v hv i).differentiableAt.comp
      (h : ℝ) ((hRd φ).differentiableAt.comp (h : ℝ) hz.differentiableAt)
    simpa only [Function.comp_def, hrot, S] using hd
  have hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry K) :=
    CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff v hv n 0
  have hfix (φ : ℝ) : Differentiable ℝ (fun q => K q φ) :=
    (hK.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hpoint (φ : ℝ) :
      (fderiv ℝ (fun q => K q φ) x) w =
        (fun k => KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
          (fun i => ((deriv (fun u : ℝ => S i u φ) (h : ℝ) : ℝ) : ℂ)) k) := by
    have hd := (hfix φ).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (h : ℝ) hz hx
    funext k
    have hs : HasDerivAt (fun u => K (z u) φ k)
        (KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
          (fun i => ((deriv (fun u : ℝ => S i u φ) (h : ℝ) : ℝ) : ℂ)) k) (h : ℝ) := by
      have ha := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
        ((hSd φ i).hasDerivAt.ofReal_comp).const_mul
          ((KWCPhys363.Uinv φ k i : ℝ) : ℂ))
      have hb := ha.const_mul (KWCPhys363.phase (-n) φ)
      simpa only [Function.comp_apply, K, KWCPhys363.mv, hrot, S] using hb
    exact ((hasDerivAt_pi.1 hd) k).unique hs
  have hD : Continuous (fun φ => fderiv ℝ (fun q => K q φ) x) :=
    kernel_derivative_continuous K hK x
  have hDI : IntervalIntegrable (fun φ => fderiv ℝ (fun q => K q φ) x)
      volume (0 : ℝ) (2 * Real.pi) :=
    hD.intervalIntegrable (0 : ℝ) (2 * Real.pi)
  have hA := CPhysCartesianFourierInterchange065.fourier_integral_hasFDerivAt v hv n 0 x
  change HasFDerivAt (fun q => ∫ φ in (0 : ℝ)..(2 * Real.pi), K q φ)
    (∫ φ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun q => K q φ) x) x at hA
  have hmain := CPhysOriginalFourierHeightDerivative094.original_heightDeriv_eq_cartesian
    v hv n t h hh
  change KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ) =
    Real.exp (t / 2) • (fderiv ℝ
      (fun q => ((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ φ in (0 : ℝ)..(2 * Real.pi), K q φ)) x w) at hmain
  rw [hmain, (hA.const_smul
    ((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ)).fderiv]
  simp only [zero_div, Real.exp_zero, one_mul, ContinuousLinearMap.smul_apply]
  rw [ContinuousLinearMap.intervalIntegral_apply hDI w]
  have hV : IntervalIntegrable (fun φ => (fderiv ℝ (fun q => K q φ) x) w)
      volume (0 : ℝ) (2 * Real.pi) :=
    (hD.clm_apply continuous_const).intervalIntegrable _ _
  funext k
  have hev := (ContinuousLinearMap.proj k : KWCPhys363.C24 →L[ℝ] ℂ).intervalIntegral_comp_comm hV
  change (∫ φ in (0 : ℝ)..(2 * Real.pi), (fderiv ℝ (fun q => K q φ) x) w k) =
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (fderiv ℝ (fun q => K q φ) x) w) k at hev
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← hev]
  simp_rw [hpoint]
  rw [mul_comm (Real.exp (t / 2) : ℂ), mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro φ _
  have hF (i : Fin 24) : deriv (fun u : ℝ => (F i u φ : ℂ)) (h : ℝ) =
      ((Real.exp (t / 2) * deriv (fun u : ℝ => S i u φ) (h : ℝ) : ℝ) : ℂ) :=
    (((hSd φ i).hasDerivAt).const_mul (Real.exp (t / 2))).ofReal_comp.deriv
  simp_rw [hF, Complex.ofReal_mul, KWCPhys363.mv]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CPhysOriginalHeightFourier137
