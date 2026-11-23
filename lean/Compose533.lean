import Values533
set_option autoImplicit false
noncomputable section
namespace KWS4S5R3
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

/-- Step 3 only. Supremum and quarter-Holder bounds are separate premises.
The arbitrary g is the pointwise representative of the nonlinear composite. -/
noncomputable def Step3Composition : Prop :=
  ∀ a : Point, ∀ R : ℝ, 0 < R → eClosedBall a R ⊆ scalarHalfSpace →
  ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∃ B : ℝ,
  ∀ u g : Point → ℝ, ContinuousOn u (eBall a R) →
    (∀ p ∈ eBall a R, |u p| ≤ C) →
    (∀ p ∈ eBall a R, ∀ q ∈ eBall a R,
      |u p-u q| ≤ D * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) →
    (∀ p ∈ eBall a R, g p = -coefficient p * Real.exp (-2*u p)) →
    CH 0 g (eBall a R) ∧ chNorm 0 g (eBall a R) ≤ ENNReal.ofReal B
end KWS4S5R3
