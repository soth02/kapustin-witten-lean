import A3HolderSpace
import A3GrowthPullback

noncomputable section
namespace KWA3HolderCollar
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary Set
open KWA3HolderSpace KWA3GrowthCalculus KWA3GrowthPullback KWA3OrdinaryTraceRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A patch covering one complete collar gives one common height and constant
for its actual pointwise growth; no extra pointwise estimate is assumed. -/
theorem weightedHolder_collar {Ω : Set Point} {K : Set BoundaryPoint}
    {a gamma : ℝ} {f : Point → E} (hΩ : HeightPatch Ω)
    (hf : WeightedHolderOn Ω a gamma f)
    (hcover : ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
      ∀ q ∈ K, ∀ y : ℝ, 0 < y → y < eta → extendPoint q y ∈ Ω) :
    HasCollarGrowth K a f := by
  obtain ⟨C,hC,hf⟩ := weightedHolder_pointwise hΩ hf
  obtain ⟨eta,heta,he1,hcover⟩ := hcover
  refine ⟨C,hC,eta,heta,he1,?_⟩
  intro q hq y hy hye
  simpa only [extendPoint,Matrix.cons_val_three] using hf (extendPoint q y) (hcover q hq y hy hye)

/-- The patches cover the actual physical images psi(K), so no coordinate
pullback or frame is silently substituted for the original correction. -/
theorem ordinaryPhysicalGrowth_of_holder_patches (d : Data) (s : Amplitude)
    (v : Correction) (a gamma : ℝ)
    (hpatches : ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
      ∃ Ω : Set Point, HeightPatch Ω ∧ WeightedHolderOn Ω a gamma (correctionValue v) ∧
        ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
          ∀ q ∈ psi d s '' K, ∀ y : ℝ, 0 < y → y < eta → extendPoint q y ∈ Ω) :
    OrdinaryPhysicalGrowth d s v a := by
  intro K hK hKo
  obtain ⟨Ω,hΩ,hv,hcover⟩ := hpatches K hK hKo
  exact weightedHolder_collar hΩ hv hcover

/-- Half-order membership on covering physical patches feeds the existing
actual-Jacobian trace bridge. It does not supply those memberships analytically. -/
theorem halfHolder_trace (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (v : Correction) (gamma : ℝ)
    (hpatches : ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
      ∃ Ω : Set Point, HeightPatch Ω ∧ WeightedHolderOn Ω (1/2) gamma (correctionValue v) ∧
        ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
          ∀ q ∈ psi d s '' K, ∀ y : ℝ, 0 < y → y < eta → extendPoint q y ∈ Ω) :
    OrdinaryHalfPowerControl d s v :=
  half_growth_trace d s hg v (ordinaryPhysicalGrowth_of_holder_patches d s v (1/2) gamma hpatches)

end KWA3HolderCollar
