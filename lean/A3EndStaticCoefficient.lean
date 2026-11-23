import A3HeightCoefficientBounds
import A3HeightBallWeight
import ScalarBackgroundImport
import A3CriticalGeometry

noncomputable section
set_option maxHeartbeats 0
namespace KWA3EndStaticCoefficient
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWStaticKWAlgebra
open KWStaticKWReconstruction KWA1BackgroundInteraction
open KWStaticKWDerivatives (reconstructedA reconstructedPhi)
open KWA3ConstantPrincipalRows KWA3EuclideanCoordinates Set

/-- Narrow scalar analytic input: BACKGROUND_BOUND_011, equations (12)-(16),
derives this estimate using S1/S2 and the classical three-dimensional interior
Poisson gradient estimate. That analytic derivation is not proved here and
this predicate is not added to the frozen scalar import. -/
def ScaledScalarGradient (d : Data) : Prop :=
  ∃ G : ℝ, 0 ≤ G ∧ ∀ p ∈ halfSpace, ∀ j : Fin 3,
    p 3 * |gradient (U d) j p| ≤ G

theorem distanceProduct_pos (d : Data) (p : Point) (hp : p ∈ halfSpace) :
    0 < distanceProduct d p := by
  have hy : 0 < p 3 := hp
  unfold distanceProduct distance
  apply mul_pos <;> apply Real.sqrt_pos.2 <;> positivity

/-- S2 alone bounds the two actual exponential-polynomial coefficients.
This uses no scalar derivative estimate and no root exclusion. -/
theorem scaled_exponential_components (d : Data) (M : ℝ)
    (hM : ∀ p ∈ halfSpace, |U d p-Real.log (p 3*distanceProduct d p)| ≤ M)
    (p : Point) (hp : p ∈ halfSpace) :
    p 3 * |Real.exp (-U d p)*Pr d p| ≤ Real.exp M ∧
    p 3 * |Real.exp (-U d p)*Pi d p| ≤ Real.exp M := by
  have hy : 0 < p 3 := hp
  have hD := distanceProduct_pos d p hp
  have hl := (abs_le.mp (hM p hp)).1
  have he := Real.exp_le_exp.mpr
    (show -U d p ≤ M-Real.log (p 3*distanceProduct d p) by linarith)
  rw [Real.exp_sub,Real.exp_log (mul_pos hy hD)] at he
  have hexp := (le_div_iff₀ (mul_pos hy hD)).mp he
  have hcomponent (k : Fin 3) : |M1 d p k| ≤ distanceProduct d p := by
    have h := KWTargetFermiRegularizerNorthBounds.regularizer_component_bound d p hp k
    change |(distanceProduct d p)⁻¹ * M1 d p k| ≤ 1 at h
    rw [abs_mul,abs_inv,abs_of_pos hD] at h
    simpa using (inv_mul_le_iff₀ hD).mp h
  have hPr : |Pr d p| ≤ distanceProduct d p := hcomponent 1
  have hPi : |Pi d p| ≤ distanceProduct d p := hcomponent 2
  constructor <;> rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  · have ht := mul_le_mul_of_nonneg_left hPr (mul_nonneg hy.le (Real.exp_pos (-U d p)).le)
    nlinarith
  · have ht := mul_le_mul_of_nonneg_left hPi (mul_nonneg hy.le (Real.exp_pos (-U d p)).le)
    nlinarith

/-- Actual full reconstructed connection and Higgs field in the original
24-component norm, globally in all physical coordinates and heights. -/
theorem global_static_field_explicit (d : Data) (G M : ℝ) (hG : 0 ≤ G)
    (hg : ∀ p ∈ halfSpace, ∀ j : Fin 3, p 3*|gradient (U d) j p| ≤ G)
    (hM : ∀ p ∈ halfSpace, |U d p-Real.log (p 3*distanceProduct d p)| ≤ M)
    (p : Point) (hp : p ∈ halfSpace) :
    ‖p 3 • correctionValue (staticBackground d) p‖ ≤ G+Real.exp M := by
  have hy : 0 < p 3 := hp
  have he := scaled_exponential_components d M hM p hp
  simp only [abs_mul,abs_of_pos (Real.exp_pos (-U d p))] at he
  have h0 := hg p hp 0
  have h1 := hg p hp 1
  have h2 := hg p hp 2
  apply norm_prod_le_iff.mpr
  constructor
  all_goals
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    fin_cases i <;> fin_cases k <;>
      simp [correctionValue,staticBackground,connection,higgs,reconstructedA,reconstructedPhi,
        staticA,staticPhi,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hy,
        abs_of_pos (Real.exp_pos _)] <;> nlinarith [Real.exp_pos M]

/-- The global static zeroth-order operator is now bounded after height
scaling. All analytic content beyond S2 remains in the named scalar-gradient
input; the coefficient itself is the actual fixed eight-row interaction. -/
theorem global_static_coefficient (d : Data) (hS2 : S2 d)
    (hgradient : ScaledScalarGradient d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ halfSpace,
      ‖p 3 • physicalCoefficient (staticBackground d) p‖ ≤ C := by
  obtain ⟨G,hG,hg⟩ := hgradient
  obtain ⟨M,hM,hcomp⟩ := hS2
  refine ⟨‖boundedInteraction‖*(G+Real.exp M),
    mul_nonneg (norm_nonneg boundedInteraction) (by positivity),?_⟩
  intro p hp
  change ‖p 3 • boundedInteraction (correctionValue (staticBackground d) p)‖ ≤ _
  rw [← map_smul]
  exact (boundedInteraction.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (global_static_field_explicit d G M hG hg hcomp p hp)
      (norm_nonneg boundedInteraction))

/-- One coefficient constant works on every physical height ball, including
centers escaping in time, horizontally, toward the boundary, or to large height. -/
theorem global_rescaled_static_coefficient (d : Data) (hS2 : S2 d)
    (hgradient : ScaledScalarGradient d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ halfSpace, ∀ q ∈ euclideanBall p (p 3/4),
      ‖p 3 • physicalCoefficient (staticBackground d) q‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := global_static_coefficient d hS2 hgradient
  refine ⟨2*C,by positivity,?_⟩
  intro p hp q hq
  have hh := (dist_le_pi_dist q p (3 : Fin 4)).trans_lt
    (euclideanBall_subset_ball p (p 3/4) hq)
  rw [Real.dist_eq] at hh
  have hp0 : 0 < p 3 := hp
  have hq0 : q ∈ halfSpace := (KWA3HeightBallWeight.height_ball_bounds p q hp hq).1
  have hlo := (abs_lt.mp hh).1
  have he := hb q hq0
  rw [norm_smul (q 3) (physicalCoefficient (staticBackground d) q),Real.norm_eq_abs,abs_of_pos hq0] at he
  rw [norm_smul (p 3) (physicalCoefficient (staticBackground d) q),Real.norm_eq_abs,abs_of_pos hp0]
  nlinarith [norm_nonneg (physicalCoefficient (staticBackground d) q)]

/-- The exact normalized-ball coefficient form consumed by ClassicalLocalC0.
The physical Lebesgue coordinates, fixed static reference and height factor
are unchanged. -/
theorem normalized_static_coefficient (d : Data) (hS2 : S2 d)
    (hgradient : ScaledScalarGradient d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ halfSpace,
      ∀ z ∈ KWA3HeightForcingLp.normalizedBall,
        ‖p 3 • physicalCoefficient (staticBackground d) (p+(p 3) • z)‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := global_rescaled_static_coefficient d hS2 hgradient
  refine ⟨C,hC,?_⟩
  intro p hp z hz
  apply hb p hp
  rw [← KWA3CriticalGeometry.dilationTranslation_image p (p 3) hp]
  exact ⟨z,hz,rfl⟩

end KWA3EndStaticCoefficient
