import ScalarNormalizedEquation
import ScalarSchauderGradient

noncomputable section
namespace KWScalarGradientDischarge
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3EndStaticCoefficient KWScalarNormalizedValue KWScalarNormalizedPotential
open KWScalarNormalizedJets KWScalarNormalizedEquation KWScalarSchauderGradient
open KWA3ScalarForcingHolder (scalarBall)

/-- The former separate global-gradient assumption follows from the already
named scalar Schauder input and literal smoothness/S1/S2. Constants precede
all physical centers; neither ordinary compactness nor an end estimate enters. -/
theorem scaledScalarGradient_of_schauder (d : Data) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hS2 : S2 d) (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder) :
    ScaledScalarGradient d := by
  obtain ⟨A,hA,hvalue⟩ := uniform_normalized_value d hS2
  obtain ⟨C,hC,hgradient⟩ := scalar_gradient_bound hSch A 32 hA (by norm_num)
  refine ⟨C,hC,?_⟩
  intro p hp j
  have hg := hgradient (normalizedScalar d p) (normalizedPotential d p)
    (normalizedScalar_smooth d hs p hp) (normalizedPotential_smooth d p).contDiffOn
    (hvalue p hp) (fun z hz => (normalizedPotential_bounds d p hp z hz).trans (by norm_num))
    (fun z hz => (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤32)).mpr
      (fun i => normalizedPotential_derivative_bound d p hp z hz i))
    (normalizedScalar_equation d hs hS1 p hp)
  have hz : KWA3ScalarRescaleDefs.transversePoint p (p 3) 0 = p := by
    ext i
    fin_cases i <;> simp [KWA3ScalarRescaleDefs.transversePoint]
  have hi := normalizedScalar_gradient d hs p 0 (by rw [hz]; exact hp) j
  rw [hz] at hi
  have hcoord := (norm_le_pi_norm (canonicalGradient (normalizedScalar d p) 0) j).trans hg
  change |KWA3ScalarRescaleDefs.spatialDeriv (normalizedScalar d p) 0 j| ≤ C at hcoord
  rw [hi,abs_mul,abs_of_pos (show 0 < p 3 from hp)] at hcoord
  exact hcoord

end KWScalarGradientDischarge
