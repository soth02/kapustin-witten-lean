import CPhysCartesianFourierIntegrand065
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped ContDiff Matrix Interval

namespace CPhysCartesianFourierInterchange065

theorem smooth_kernel_integral_hasFDerivAt
    (K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24)
    (hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K))
    (z0 : KWCPhys363.Cartesian) :
    HasFDerivAt (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α)
      (∫ α in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun z => K z α) z0) z0 := by
  have hfix (α : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => K z α) :=
    hK.comp (contDiff_id.prodMk contDiff_const)
  have hang (z : KWCPhys363.Cartesian) : Continuous (K z) :=
    (hK.comp (contDiff_const.prodMk contDiff_id)).continuous
  let D : KWCPhys363.Cartesian × ℝ →
      (KWCPhys363.Cartesian →L[ℝ] KWCPhys363.C24) :=
    fun za => fderiv ℝ (fun z => K z za.2) za.1
  have haux : ContDiff ℝ (∞ : WithTop ℕ∞)
      (Function.uncurry (fun za : KWCPhys363.Cartesian × ℝ =>
        fun z : KWCPhys363.Cartesian => K z za.2)) :=
    hK.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hD : Continuous D :=
    Continuous.fderiv haux continuous_fst (by simp)
  have hcompact : IsCompact (closedBall z0 (1 : ℝ) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall z0 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hD.continuousOn
  have hab : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hbound : ∀ᵐ α ∂volume.restrict (Ι (0 : ℝ) (2 * Real.pi)),
      ∀ z ∈ ball z0 (1 : ℝ), ‖fderiv ℝ (fun x => K x α) z‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with α hα
    intro z hz
    exact hB (z, α) ⟨ball_subset_closedBall hz,
      (uIcc_of_le hab) ▸ (uIoc_subset_uIcc hα)⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le'' (by norm_num : (0 : ℝ) < 1)
    (Eventually.of_forall fun z => (hang z).aestronglyMeasurable)
    ((hang z0).intervalIntegrable 0 (2 * Real.pi))
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hbound (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B)
      volume 0 (2 * Real.pi))
    (Eventually.of_forall fun α z _ =>
      ((hfix α).differentiable (by simp)).differentiableAt.hasFDerivAt)

theorem fourier_integral_hasFDerivAt
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (z0 : KWCPhys363.Cartesian) :
    let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
      fun z α k =>
        KWCPhys363.phase (-n) α *
          KWCPhys363.mv (KWCPhys363.Uinv α)
            (fun i : Fin 24 =>
              (KWCPhys363.sourceValue v
                ((Real.exp t) •
                  ![Real.cos α * z 0 - Real.sin α * z 1,
                    Real.sin α * z 0 + Real.cos α * z 1,
                    z 2]) i : ℂ)) k
    HasFDerivAt
      (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α)
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fun z => K z α) z0) z0 := by
  dsimp only
  let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
    fun z α k => KWCPhys363.phase (-n) α *
      KWCPhys363.mv (KWCPhys363.Uinv α)
        (fun i : Fin 24 => (KWCPhys363.sourceValue v
          ((Real.exp t) • ![Real.cos α * z 0 - Real.sin α * z 1,
            Real.sin α * z 0 + Real.cos α * z 1, z 2]) i : ℂ)) k
  change HasFDerivAt (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α)
    (∫ α in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun z => K z α) z0) z0
  have hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K) :=
    CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff v hv n t
  exact smooth_kernel_integral_hasFDerivAt K hK z0

end CPhysCartesianFourierInterchange065
