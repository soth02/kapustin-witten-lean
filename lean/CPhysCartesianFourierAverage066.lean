import CPhysBanachAngularInterchange067
import CPhysCartesianFourierIntegrand065
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix
universe u

namespace CPhysCartesianFourierAverage066

/-- The source's partial spatial derivative is jointly smooth in space and angle. -/
private theorem partial_spatial_fderiv_contDiff
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : KWCPhys363.Cartesian → ℝ → E)
    (hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K)) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun za : KWCPhys363.Cartesian × ℝ =>
        fderiv ℝ (fun x => K x za.2) za.1) := by
  have haux : ContDiff ℝ (∞ : WithTop ℕ∞)
      (Function.uncurry (fun za : KWCPhys363.Cartesian × ℝ =>
        fun x : KWCPhys363.Cartesian => K x za.2)) :=
    hK.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact haux.fderiv contDiff_fst (by simp)

/-- E, its instances and K are quantified INSIDE the induction assertion.
The successor therefore applies the induction hypothesis to Cartesian →L[ℝ] E. -/
private theorem kernel_integral_contDiff_nat (m : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (K : KWCPhys363.Cartesian → ℝ → E),
      ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K) →
      ContDiff ℝ (m : WithTop ℕ∞)
        (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) := by
  induction m with
  | zero =>
      intro E _ _ _ K hK
      apply contDiff_zero.mpr
      have hd : Differentiable ℝ
          (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) :=
        fun z => (CPhysBanachAngularInterchange067.smooth_kernel_integral_hasFDerivAt
          K hK z).differentiableAt
      exact hd.continuous
  | succ m ih =>
      intro E _ _ _ K hK
      let D : KWCPhys363.Cartesian → ℝ → (KWCPhys363.Cartesian →L[ℝ] E) :=
        fun z α => fderiv ℝ (fun x => K x α) z
      have hD : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry D) :=
        partial_spatial_fderiv_contDiff K hK
      have hJ : ContDiff ℝ (m : WithTop ℕ∞)
          (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), D z α) :=
        ih (KWCPhys363.Cartesian →L[ℝ] E) D hD
      have hs : ContDiff ℝ ((m : WithTop ℕ∞) + 1)
          (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) :=
        contDiff_succ_iff_hasFDerivAt.mpr
          ⟨(fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), D z α), hJ,
            fun z => CPhysBanachAngularInterchange067.smooth_kernel_integral_hasFDerivAt
              K hK z⟩
      simpa only [Nat.cast_succ] using hs

private theorem kernel_integral_contDiff_infty
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : KWCPhys363.Cartesian → ℝ → E)
    (hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K)) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) :=
  contDiff_infty.mpr (fun m => kernel_integral_contDiff_nat m E K hK)

theorem fourier_average_contDiff
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ) :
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
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : KWCPhys363.Cartesian =>
        (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
          (∫ α in (0 : ℝ)..(2 * Real.pi), K z α))) := by
  dsimp only
  exact contDiff_const.smul
    (kernel_integral_contDiff_infty _
      (CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff v hv n t))

end CPhysCartesianFourierAverage066
