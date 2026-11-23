import CPhysData
import A3SliceCore
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
open scoped ContDiff Matrix

namespace CPhysCartesianFourierIntegrand065

/-- Fixed coordinate extraction of the literal source, using only the smoothness clause. -/
theorem source_coordinate_contDiff
    (v : KWA3StaticSlices.SliceCorrection)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) (KWA3SliceCore.sliceValue v))
    (k : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => KWCPhys363.sourceValue v z k) := by
  unfold KWCPhys363.sourceValue
  split_ifs with h
  · exact (contDiff_apply_apply ℝ ℝ _ _).comp hs.fst
  · exact (contDiff_apply_apply ℝ ℝ _ _).comp hs.snd

section MatrixEntries
attribute [local instance] Matrix.linftyOpSemiNormedRing
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The matrix norm is local to the proof; this statement has only scalar norms. -/
theorem inverse_entry_contDiff (i j : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun a : ℝ => KWCPhys363.Uinv a i j) := by
  let ev : KWCPhys363.Mat24 →L[ℝ] ℝ :=
    { toLinearMap :=
        (LinearMap.proj j : (Fin 24 → ℝ) →ₗ[ℝ] ℝ).comp
          (LinearMap.proj i : KWCPhys363.Mat24 →ₗ[ℝ] (Fin 24 → ℝ))
      cont := continuous_apply_apply i j }
  have he : ContDiff ℝ (∞ : WithTop ℕ∞)
      (NormedSpace.exp ℝ : KWCPhys363.Mat24 → KWCPhys363.Mat24) :=
    contDiff_iff_contDiffAt.mpr (fun A => (NormedSpace.exp_analytic A).contDiffAt)
  have ha : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun a : ℝ => -(a • KWCPhys363.G)) :=
    (contDiff_id.smul contDiff_const).neg
  have hh := ev.contDiff.comp (he.comp ha)
  change ContDiff ℝ (∞ : WithTop ℕ∞)
    (fun a : ℝ => NormedSpace.exp ℝ (-(a • KWCPhys363.G)) i j) at hh
  unfold KWCPhys363.Uinv KWCPhys363.U
  simp only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_exp]
  exact hh
end MatrixEntries

theorem rotation_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞)
    (fun za : KWCPhys363.Cartesian × ℝ =>
      (![Real.cos za.2 * za.1 0 - Real.sin za.2 * za.1 1,
         Real.sin za.2 * za.1 0 + Real.cos za.2 * za.1 1,
         za.1 2] : KWCPhys363.Cartesian)) := by
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun za : KWCPhys363.Cartesian × ℝ => Real.cos za.2) :=
    Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun za : KWCPhys363.Cartesian × ℝ => Real.sin za.2) :=
    Real.contDiff_sin.comp contDiff_snd
  have hx (i : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun za : KWCPhys363.Cartesian × ℝ => za.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa using (hc.mul (hx 0)).sub (hs.mul (hx 1))
  · simpa using (hs.mul (hx 0)).add (hc.mul (hx 1))
  · simpa using hx 2

theorem phase_contDiff (n : ℤ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (KWCPhys363.phase n) := by
  unfold KWCPhys363.phase
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem fourier_integrand_contDiff
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun za : KWCPhys363.Cartesian × ℝ =>
        fun k : Fin 24 =>
          KWCPhys363.phase (-n) za.2 *
            KWCPhys363.mv (KWCPhys363.Uinv za.2)
              (fun i : Fin 24 =>
                (KWCPhys363.sourceValue v
                  ((Real.exp t) •
                    ![Real.cos za.2 * za.1 0 - Real.sin za.2 * za.1 1,
                      Real.sin za.2 * za.1 0 + Real.cos za.2 * za.1 1,
                      za.1 2]) i : ℂ)) k) := by
  have hp := (phase_contDiff (-n)).comp
    (contDiff_snd : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun za : KWCPhys363.Cartesian × ℝ => za.2))
  have hr := (contDiff_const (c := Real.exp t)).smul rotation_contDiff
  apply contDiff_pi.mpr
  intro k
  apply hp.mul
  unfold KWCPhys363.mv
  apply ContDiff.sum
  intro i hi
  exact (Complex.ofRealCLM.contDiff.comp
    ((inverse_entry_contDiff k i).comp contDiff_snd)).mul
    (Complex.ofRealCLM.contDiff.comp
      ((source_coordinate_contDiff v hv.1 i).comp hr))

end CPhysCartesianFourierIntegrand065
