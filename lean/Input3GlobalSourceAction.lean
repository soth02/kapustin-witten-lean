import Input3GlobalSourceCover
import Input3LocalSourceAction
import Input3SourceCollars

open KWTargetPerturbation MeasureTheory Set Filter Input3PhysicalKernel
open MWLitSmoothCutoffAdmissibility1197 Input3SourceCutoffs
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3GlobalSource

/-- The whole 920 source cell, with both height ends and the true diagonal included.
The admissibility conditions are the original interior cell, periodicity and RhoBound. -/
theorem psi_integrable (i : Fin 5) (h : Point → KWFmu370.St)
    (hc : ContinuousOn h KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 h)
    {C : ℝ} (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    Integrable (psi i h p) sourceMeasure := by
  have hs : p ∈ KWMW272.Slab := hp.2
  obtain ⟨L,U⟩ := Input3SourceCollars.psi_integrable p hs h hc C (source_bound hR) i
  exact join hs.1 hs.2 L U (Input3SourceBand.psi_integrable_band i h hc hP hC hR hp)

/-- The successive one-sided limits in 920. The first holds at every fixed radial parameter. -/
theorem cutoff_limits (i : Fin 5) (h : Point → KWFmu370.St)
    (hc : ContinuousOn h KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 h)
    {C : ℝ} (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h) {p : Point} (hp : p ∈ KWMW268.Q0box 0)
    {θ : ℝ → ℝ} (hθ : θ ∈ ThetaSmooth1197) :
    (∀ ε : ℝ, Tendsto (fun η : ℝ => ∫ q, (Ioo η (4-η)).indicator (fun _ => (1:ℝ)) (q 3) •
        θ (rT p q / ε) • psi i h p q ∂sourceMeasure) (𝓝[>] 0)
        (𝓝 (∫ q, θ (rT p q / ε) • psi i h p q ∂sourceMeasure))) ∧
    Tendsto (fun ε : ℝ => ∫ q, θ (rT p q / ε) • psi i h p q ∂sourceMeasure) (𝓝[>] 0)
        (𝓝 (action i h p - mass i p (h p))) := by
  have H := psi_integrable i h hc hP hC hR hp
  exact ⟨fun ε => eta_first i h p hθ ε H, eps_second i h p hθ H⟩

end Input3GlobalSource
