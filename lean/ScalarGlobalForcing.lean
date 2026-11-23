import A3EndStaticCoefficient
import A3ScalarRescaleDefs
import A3ScalarHeightBalls

noncomputable section
namespace KWScalarGlobalForcing
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWStaticKWReconstruction KWA3EndStaticCoefficient
open KWA3ScalarRescaleDefs

/-- Literal four-coordinate scalar equation, with no derivative estimate. -/
theorem actual_laplacian_equation (d : Data) (hS1 : S1 d)
    (p : Point) (hp : p ∈ halfSpace) :
    KWStaticKWReconstruction.laplacian (U d) p =
      -((Pr d p)^2 + (Pi d p)^2) * Real.exp (-2 * U d p) := by
  have he := hS1 (KWScalarCoordinateBridge.spatialPoint p) hp
  rw [← KWPolynomialKWReconstruction.lifted_residual (roots d) d.scalar p] at he
  change KWStaticKWReconstruction.laplacian (U d) p +
    ((Pr d p)^2 + (Pi d p)^2) * Real.exp (-2 * U d p) = 0 at he
  linarith

/-- Uniform global forcing bound from the actual S1/S2 clauses. The safe
factor two uses the two separately certified polynomial components. -/
theorem scaled_laplacian_bound (d : Data) (hS1 : S1 d) (M : ℝ)
    (hM : ∀ p ∈ halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M)
    (p : Point) (hp : p ∈ halfSpace) :
    (p 3)^2 * |KWStaticKWReconstruction.laplacian (U d) p| ≤
      2 * Real.exp (2 * M) := by
  obtain ⟨hr, hi⟩ := scaled_exponential_components d M hM p hp
  have he : (Real.exp (-U d p))^2 = Real.exp (-2 * U d p) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hE : (Real.exp M)^2 = Real.exp (2 * M) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hy : 0 < p 3 := hp
  have hr0 : 0 ≤ p 3 * |Real.exp (-U d p) * Pr d p| := by positivity
  have hi0 : 0 ≤ p 3 * |Real.exp (-U d p) * Pi d p| := by positivity
  have hrs := sq_le_sq₀ hr0 (Real.exp_pos M).le |>.2 hr
  have his := sq_le_sq₀ hi0 (Real.exp_pos M).le |>.2 hi
  rw [mul_pow, sq_abs, mul_pow, he, hE] at hrs his
  rw [actual_laplacian_equation d hS1 p hp, abs_mul,
    abs_neg, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    abs_of_pos (Real.exp_pos _)]
  nlinarith

/-- S2 chooses the global forcing constant before every physical center. -/
theorem uniform_scaled_laplacian (d : Data) (hS1 : S1 d) (hS2 : S2 d) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ p ∈ halfSpace,
      (p 3)^2 * |KWStaticKWReconstruction.laplacian (U d) p| ≤ F := by
  obtain ⟨M, _, hM⟩ := hS2
  exact ⟨2 * Real.exp (2 * M), by positivity,
    fun p hp => scaled_laplacian_bound d hS1 M hM p hp⟩

/-- The actual Poisson forcing evaluated on every translated height cube.
The h-squared factor is the second-order rescaling factor; this theorem is
an estimate of that expression, not an unproved derivative identification. -/
theorem uniform_height_cube_forcing (d : Data) (hS1 : S1 d) (hS2 : S2 d) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ p ∈ halfSpace,
      ∀ z ∈ KWA3ScalarForcingHolder.scalarBall,
      |(p 3)^2 * KWStaticKWReconstruction.laplacian (U d)
        (transversePoint p (p 3) z)| ≤ F := by
  obtain ⟨F, hF, hbound⟩ := uniform_scaled_laplacian d hS1 hS2
  refine ⟨4 * F, by positivity, ?_⟩
  intro p hp z hz
  obtain ⟨hq, hscale, _⟩ :=
    KWA3ScalarHeightBalls.transverse_height_bounds p hp z hz
  have he := hbound (transversePoint p (p 3) z) hq
  have hsquare : (p 3)^2 ≤ 4 * ((transversePoint p (p 3) z) 3)^2 := by
    have hy : 0 < p 3 := hp
    nlinarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hh := mul_le_mul_of_nonneg_right hsquare
    (abs_nonneg (KWStaticKWReconstruction.laplacian (U d)
      (transversePoint p (p 3) z)))
  nlinarith

end KWScalarGlobalForcing
