import A3EndTailActual
import A3EndExteriorGeometry
import A3QuantitativeLocalC0

noncomputable section
namespace KWA3EndTailBalls
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWMinimumTarget KWTargetBoundary KWA3PhysicalWeakField KWA3EuclideanCoordinates
open KWA3EndTail KWA3EndTailActual KWA3EndExteriorGeometry KWA3QuantitativeLocalC0
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem height_ball_L4_le_tail (v : Correction) (p : Point) (hp : p ∈ halfSpace) :
    localL4 v p ≤ tailL4 (euclideanState ∘ correctionValue v) ((3/4)*radius p) := by
  apply eLpNorm_mono_measure
  exact Measure.restrict_mono (fun q hq => height_ball_exterior p q hp hq) le_rfl

/-- No radius decay rate is asserted. L4 integrability gives one eventual
threshold controlling every far center and every positive height. -/
theorem localL4_eventually_small (v : Correction)
    (hv : MemLp (euclideanState ∘ correctionValue v) 4 halfSpaceMeasure)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ D : ℝ in atTop, ∀ p ∈ halfSpace, D < radius p → (localL4 v p).toReal < eps := by
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp
    (finite_tail_tendsto_zero _ hv)
  have he : ∀ᶠ R : ℝ in atTop,
      (tailL4 (euclideanState ∘ correctionValue v) R).toReal < eps :=
    ht.eventually (by simpa using eventually_lt_nhds heps)
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop ((4/3)*R)] with D hD p hp hDp
  have hRp : R ≤ (3/4)*radius p := by linarith
  have hfinite : tailL4 (euclideanState ∘ correctionValue v) ((3/4)*radius p) ≠ ⊤ :=
    ((tailL4_le_global _ _).trans_lt hv.2).ne
  exact (ENNReal.toReal_mono hfinite (height_ball_L4_le_tail v p hp)).trans_lt (hR _ hRp)

/-- Actual carrier supplier for the exterior C0 consumer; global finite L4
and eventual local smallness are derived, not extra supplied hypotheses. -/
theorem small_actual_localL4_eventually_small (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu : ℝ, 0 ≤ nu → ∀ X : EnergyCarrier nu, ∀ v : Correction,
      SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      MemLp (euclideanState ∘ correctionValue v) 4 halfSpaceMeasure ∧
      ∀ eps : ℝ, 0 < eps → ∀ᶠ D : ℝ in atTop,
        ∀ p ∈ halfSpace, D < radius p → (localL4 v p).toReal < eps := by
  obtain ⟨rho,hrho,h⟩ := small_actual_smooth_L4_tail d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs nu hnu X v hv he
  have hm := (h s hs nu hnu X v hv he).1
  exact ⟨hm,localL4_eventually_small v hm⟩

end KWA3EndTailBalls
