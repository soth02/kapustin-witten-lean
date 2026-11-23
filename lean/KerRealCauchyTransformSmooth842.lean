import KerRealCauchyTransformFirstDerivative839
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
namespace KerRealCauchyTransformSmooth842

/-- The harmless radius margin includes its boundary in the strict zero region. -/
theorem directional_support
    (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ) (A : ℝ)
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (y : ℂ × ℝ) (w : ℂ) (t : ℝ) (ht : t ∈ J) (hw : A + 1 ≤ ‖w‖) :
    fderiv ℝ q (w,t) y = 0 := by
  rw [KerRealCauchyTransformFirstDerivative839.fderiv_zero_exterior
    J hJ q A hsupp (w,t) ht (by dsimp; linarith)]
  rfl

/-- Scalar evaluations of the genuine Bochner derivative integral. -/
theorem derivative_apply_eq
    (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ) (A : ℝ) (hA : 0 < A)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {p : ℂ × ℝ | p.2 ∈ J})
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (p y : ℂ × ℝ) (hp : p.2 ∈ J) :
    fderiv ℝ (fun u : ℂ × ℝ => ∫ v : ℂ,
      (Real.pi : ℂ)⁻¹ * v⁻¹ * q (u.1-v,u.2)) p y =
      ∫ v : ℂ, (Real.pi : ℂ)⁻¹ * v⁻¹ * (fderiv ℝ q (p.1-v,p.2) y) := by
  obtain ⟨hi, hd⟩ := KerRealCauchyTransformFirstDerivative839.hasFDerivAt_cauchy_transform
    J hJ q A hA hq hsupp p hp
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hi y]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v => by
    dsimp only
    rw [ContinuousLinearMap.smul_apply,
      KerRealCauchyTransformFirstDerivative839.shifted_fderiv]
    rfl

/-- Induction stays in the scalar codomain; finite-dimensionality reconstructs the derivative. -/
theorem cauchy_transform_contDiffOn_nat (n : ℕ)
    (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ) (A : ℝ) (hA : 0 < A)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {p : ℂ × ℝ | p.2 ∈ J})
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0) :
    ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : ℂ × ℝ => ∫ v : ℂ, (Real.pi : ℂ)⁻¹ * v⁻¹ * q (p.1-v,p.2))
      {p : ℂ × ℝ | p.2 ∈ J} := by
  have hopen : IsOpen {p : ℂ × ℝ | p.2 ∈ J} := hJ.preimage continuous_snd
  have hdiff : DifferentiableOn ℝ
      (fun p : ℂ × ℝ => ∫ v : ℂ, (Real.pi : ℂ)⁻¹ * v⁻¹ * q (p.1-v,p.2))
      {p : ℂ × ℝ | p.2 ∈ J} := by
    intro p hp
    exact (KerRealCauchyTransformFirstDerivative839.hasFDerivAt_cauchy_transform
      J hJ q A hA hq hsupp p hp).2.differentiableAt.differentiableWithinAt
  induction n generalizing q A with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hopen).mpr
    refine ⟨hdiff, ?_, contDiffOn_clm_apply.mpr ?_⟩
    · intro hn
      simp at hn
    · intro y
      have hqs : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun u => fderiv ℝ q u y) {p : ℂ × ℝ | p.2 ∈ J} :=
        (hq.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
      have hs : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A + 1 ≤ ‖w‖ →
          (fun u => fderiv ℝ q u y) (w,t) = 0 :=
        directional_support J hJ q A hsupp y
      have h := ih (fun u => fderiv ℝ q u y) (A+1) (by linarith) hqs hs (by
        intro p hp
        exact (KerRealCauchyTransformFirstDerivative839.hasFDerivAt_cauchy_transform
          J hJ (fun u => fderiv ℝ q u y) (A+1) (by linarith) hqs hs p hp).2.differentiableAt.differentiableWithinAt)
      apply h.congr
      intro p hp
      exact derivative_apply_eq J hJ q A hA hq hsupp p y hp

theorem cauchy_transform_contDiffOn
    (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ) (A : ℝ) (hA : 0 < A)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {p : ℂ × ℝ | p.2 ∈ J})
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun p : ℂ × ℝ => ∫ v : ℂ, (Real.pi : ℂ)⁻¹ * v⁻¹ * q (p.1-v,p.2))
      {p : ℂ × ℝ | p.2 ∈ J} := by
  exact contDiffOn_infty.mpr fun n =>
    cauchy_transform_contDiffOn_nat n J hJ q A hA hq hsupp
end KerRealCauchyTransformSmooth842
