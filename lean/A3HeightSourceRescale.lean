import A3HeightSourceGlobal
import A3HeightForcingLp

noncomputable section
namespace KWA3HeightSourceRescale
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA3ConstantPrincipalRows KWA3HeightSourceGlobal KWA3HeightForcingLp
open KWA3EuclideanCoordinates Set Metric

/-- The lower height bound is essential: a height ball never touches the
singular boundary, and its scaled points have height at least 3h/4. -/
theorem rescaled_height_bounds (p z : Point) (hp : p ∈ halfSpace)
    (hz : z ∈ normalizedBall) :
    0 < (p+(p 3) • z) 3 ∧ (3/4 : ℝ)*p 3 ≤ (p+(p 3) • z) 3 := by
  have hs := (dist_le_pi_dist z (0 : Point) (3 : Fin 4)).trans_lt
    (euclideanBall_subset_ball 0 (1/4) hz)
  simp only [Real.dist_eq,Pi.zero_apply,sub_zero] at hs
  have hh : 0 < p 3 := hp
  have hlo := (abs_lt.mp hs).1
  change 0 < p 3+p 3*z 3 ∧ (3/4 : ℝ)*p 3 ≤ p 3+p 3*z 3
  constructor <;> nlinarith [mul_pos hh (sub_pos.mpr hlo)]

/-- A concrete coarse source bound rescaled into the forced first-order
equation. The h squared multiplies the source, leaving one power of h. -/
theorem rescaled_forcing_of_height_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : Point → E) (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (he : ∀ q ∈ halfSpace, ‖e q‖ ≤ C*a/q 3)
    (p : Point) (hp : p ∈ halfSpace) (z : Point) (hz : z ∈ normalizedBall) :
    ‖rescaledForcing p e z‖ ≤ ((4/3 : ℝ)*C)*a*p 3 := by
  obtain ⟨hq,hlow⟩ := rescaled_height_bounds p z hp hz
  have hh : 0 < p 3 := hp
  have hratio : (p 3)^2/(p+(p 3) • z) 3 ≤ (4/3 : ℝ)*p 3 := by
    apply (div_le_iff₀ hq).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlow hh.le]
  rw [rescaledForcing_norm]
  calc
    _ ≤ (p 3)^2 * (C*a/(p+(p 3) • z) 3) :=
      mul_le_mul_of_nonneg_left (he _ hq) (sq_nonneg _)
    _ = (C*a) * ((p 3)^2/(p+(p 3) • z) 3) := by ring
    _ ≤ (C*a) * ((4/3 : ℝ)*p 3) := mul_le_mul_of_nonneg_left hratio (mul_nonneg hC ha)
    _ = _ := by ring

/-- The literal independent-bend source supplies the bound, with all scalar
inputs exposed. There is no assumed forcing estimate or elliptic conclusion. -/
theorem small_actual_rescaled_forcing (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ p ∈ halfSpace, ∀ z ∈ normalizedBall,
        ‖rescaledForcing p (physicalForcing (approximation d s)) z‖ ≤ C*amplitudeSize s*p 3 := by
  obtain ⟨C,hC,rho,hrho,h⟩ := small_physical_forcing_height d hd beta hI hb1 hb2
  refine ⟨(4/3 : ℝ)*C,by positivity,rho,hrho,?_⟩
  intro s hs p hp z hz
  exact rescaled_forcing_of_height_bound _ C (amplitudeSize s) hC
    (by unfold amplitudeSize; positivity) (h s hs) p hp z hz

end KWA3HeightSourceRescale
