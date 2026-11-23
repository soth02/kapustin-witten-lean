import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace ContDiff
namespace Input1FourierReconstruction

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def compactTest (φ : X → ℂ) (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    SchwartzMap X ℂ where
  toFun := φ
  smooth' := hc
  decay' k n := by
    let F := fun x : X => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ x‖
    have hF : Continuous F := (continuous_norm.pow k).mul
      (hc.continuous_iteratedFDeriv (n := (∞ : WithTop ℕ∞)) (m := n) (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm
    have hS : HasCompactSupport F := ((hs.iteratedFDeriv n).norm).mul_left
    obtain ⟨C, hC⟩ := (hS.isCompact_range hF).bddAbove
    exact ⟨C, fun x => hC (Set.mem_range_self x)⟩

private theorem forward_pair {u v : X → ℂ} (hu : Integrable u) (hv : Integrable v) :
    (∫ x, 𝓕 u x * v x) = ∫ x, u x * 𝓕 v x := by
  have hflip : (innerₗ X : X →ₗ[ℝ] X →ₗ[ℝ] ℝ).flip = innerₗ X :=
    LinearMap.ext₂ fun x y => real_inner_comm _ _
  simpa only [Real.fourierIntegral, hflip, smul_eq_mul] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ X)
      Real.continuous_fourierChar continuous_inner hu hv)

private theorem inverse_pair {u v : X → ℂ} (hu : Integrable u) (hv : Integrable v) :
    (∫ x, 𝓕⁻ u x * v x) = ∫ x, u x * 𝓕⁻ v x := by
  have hflip : (-innerₗ X : X →ₗ[ℝ] X →ₗ[ℝ] ℝ).flip = -innerₗ X :=
    LinearMap.ext₂ fun x y => congrArg Neg.neg (real_inner_comm _ _)
  simpa only [Real.fourierIntegralInv, hflip, smul_eq_mul] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ X)
      Real.continuous_fourierChar continuous_inner.neg hu hv)

/-- Inversion almost everywhere for a possibly discontinuous integrable input. -/
theorem ae_inversion {f : X → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  have hcont : Continuous (𝓕⁻ (𝓕 f)) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ X) Real.continuous_fourierChar continuous_inner.neg hF
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hcont.locallyIntegrable
  intro φ hφ hs
  let t := compactTest (fun x => (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
    (hs.comp_left (g := Complex.ofReal) (by simp))
  have ht : Integrable (t : X → ℂ) := t.integrable
  have htF : Integrable (𝓕 (t : X → ℂ)) := (SchwartzMap.fourierTransformCLM ℂ t).integrable
  have hti : Integrable (𝓕⁻ (t : X → ℂ)) := by
    have e : 𝓕⁻ (t : X → ℂ) = fun x => 𝓕 (t : X → ℂ) (-x) := funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)
    rw [e]
    exact htF.comp_neg
  change (∫ x, φ x • f x) = ∫ x, φ x • (𝓕⁻ (𝓕 f)) x
  simp only [Complex.real_smul]
  change (∫ x, t x * f x) = ∫ x, t x * 𝓕⁻ (𝓕 f) x
  rw [← inverse_pair ht hF, ← forward_pair hti hf, t.continuous.fourier_inversion_inv ht htF]

end Input1FourierReconstruction
