import Join528
set_option autoImplicit false
noncomputable section
namespace KWS4S5R3
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology ENNReal

theorem lap_eq_rhs {L U v : ℕ → Point → ℝ} (hv : KWS4S5.S4Family L U v)
    {n : ℕ} (hn : 2 ≤ n) {p : Point} (hp : p ∈ eBall (center n) (radius n)) :
    classicalLap (v n) p = -coefficient p * Real.exp (-2 * v n p) := by
  have h := (hv n hn).2.1 p hp
  unfold KWEJoin467.residual at h
  linarith

theorem lp4_le_of_bound {f : Point → ℝ} {s : Set Point} {C : ℝ}
    (hs : MeasurableSet s) (h : ∀ p ∈ s, |f p| ≤ C) :
    lp4 f s ≤ MeasureTheory.volume s ^ (1/4 : ℝ) * ENNReal.ofReal C := by
  have hb : ∀ᵐ p ∂(MeasureTheory.volume.restrict s), ‖f p‖ ≤ C :=
    (MeasureTheory.ae_restrict_iff' hs).2 (Filter.Eventually.of_forall (fun p hp => by simpa using h p hp))
  simpa [lp4, MeasureTheory.Measure.restrict_apply_univ] using
    (MeasureTheory.eLpNorm_le_of_ae_bound (p := (4 : ℝ≥0∞)) hb)
end KWS4S5R3
