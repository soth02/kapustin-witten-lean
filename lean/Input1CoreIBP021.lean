import Input1CoreProduct021
import ScalarSphereIBP016
import Mathlib.MeasureTheory.Integral.Bochner.Set
import CoreDifferential717
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set KWKerRealSourceBindCore717
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CoreIBP021

theorem core_pairing_ibp_round (xi eta : Core) (j : Fin 3) :
    Integrable (fun p : Sphere => ⟪nablaS xi p j, eta.val p⟫_ℝ) roundArea ∧
    Integrable (fun p : Sphere => ⟪xi.val p, nablaS eta p j⟫_ℝ) roundArea ∧
    Integrable (fun p : Sphere => p.val j * ⟪xi.val p, eta.val p⟫_ℝ) roundArea ∧
    (∫ p : Sphere, ⟪nablaS xi p j, eta.val p⟫_ℝ ∂roundArea) +
      (∫ p : Sphere, ⟪xi.val p, nablaS eta p j⟫_ℝ ∂roundArea) =
      2 * (∫ p : Sphere, p.val j * ⟪xi.val p, eta.val p⟫_ℝ ∂roundArea) := by
  letI : IsFiniteMeasure roundArea := by unfold roundArea; infer_instance
  have ha := ((nablaS_continuous xi j).inner (𝕜 := ℝ) (core_continuous eta)).integrable_of_hasCompactSupport
    (μ := roundArea) (HasCompactSupport.of_compactSpace _)
  have hb := ((core_continuous xi).inner (𝕜 := ℝ) (nablaS_continuous eta j)).integrable_of_hasCompactSupport
    (μ := roundArea) (HasCompactSupport.of_compactSpace _)
  have hc := ((continuous_coordinate j).mul
    ((core_continuous xi).inner (𝕜 := ℝ) (core_continuous eta))).integrable_of_hasCompactSupport
    (μ := roundArea) (HasCompactSupport.of_compactSpace _)
  refine ⟨ha, hb, hc, ?_⟩
  have hg : ContDiff ℝ 1 (fun q : Space =>
      ⟪ambientExtension xi q, ambientExtension eta q⟫_ℝ) :=
    ((ambientExtension_smooth xi).inner ℝ (ambientExtension_smooth eta)).of_le (by simp)
  have hs := (Input1ScalarSphereIBP016.scalar_sphere_ibp _ j hg).2.2
  have hp (p : Sphere) := Input1CoreProduct021.core_pairing_product xi eta p j
  change (∫ p : Sphere, (fderiv ℝ (fun q : Space =>
    ⟪ambientExtension xi q, ambientExtension eta q⟫_ℝ) p.val)
    (sigma j - p.val j • p.val) ∂roundArea) = _ at hs
  simp only [Input1CoreProduct021.tangentProjection_sigma] at hp
  rw [← integral_add ha hb]
  simpa only [← hp, ambientExtension_restrict] using hs

theorem core_zero_off_upper (xi : Core) (p : Sphere) (hp : p ∉ upper) : xi.val p = 0 := by
  by_contra h
  exact hp (xi.property.2.2 (subset_closure h))

theorem core_pairing_ibp_upper (xi eta : Core) (j : Fin 3) :
    Integrable (fun p : Sphere => ⟪nablaS xi p j, eta.val p⟫_ℝ) area ∧
    Integrable (fun p : Sphere => ⟪xi.val p, nablaS eta p j⟫_ℝ) area ∧
    Integrable (fun p : Sphere => p.val j * ⟪xi.val p, eta.val p⟫_ℝ) area ∧
    (∫ p : Sphere, ⟪nablaS xi p j, eta.val p⟫_ℝ ∂area) +
      (∫ p : Sphere, ⟪xi.val p, nablaS eta p j⟫_ℝ ∂area) =
      2 * (∫ p : Sphere, p.val j * ⟪xi.val p, eta.val p⟫_ℝ ∂area) := by
  obtain ⟨ha, hb, hc, he⟩ := core_pairing_ibp_round xi eta j
  refine ⟨ha.restrict, hb.restrict, hc.restrict, ?_⟩
  have ea : (∫ p : Sphere, ⟪nablaS xi p j, eta.val p⟫_ℝ ∂area) =
      ∫ p : Sphere, ⟪nablaS xi p j, eta.val p⟫_ℝ ∂roundArea := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [core_zero_off_upper eta p hp, inner_zero_right]
  have eb : (∫ p : Sphere, ⟪xi.val p, nablaS eta p j⟫_ℝ ∂area) =
      ∫ p : Sphere, ⟪xi.val p, nablaS eta p j⟫_ℝ ∂roundArea := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [core_zero_off_upper xi p hp, inner_zero_left]
  have ec : (∫ p : Sphere, p.val j * ⟪xi.val p, eta.val p⟫_ℝ ∂area) =
      ∫ p : Sphere, p.val j * ⟪xi.val p, eta.val p⟫_ℝ ∂roundArea := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [core_zero_off_upper xi p hp, inner_zero_left, mul_zero]
  rw [ea, eb, ec]
  exact he
end Input1CoreIBP021
