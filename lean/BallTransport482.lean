import Gradient482
import Smooth474
set_option autoImplicit false
noncomputable section
namespace KWIdent482
open KWCoordinateLaplacian KWNamed454 KWP7Ball459 KWAssembly474
open KWEnergyStepC3AK083N361 KWEnergyStepC3PtDiff402

theorem enorm_coords (z : Space) : KWNamed454.enorm (coords z) = ‖z‖ := by
  rw [enorm_eq_norm, vec_coords]

theorem rescale_C0_space (d : KWTargetApproximation.Data) (j : Fin 2) (dp eta : ℝ)
    (ha : 0 < d.a) (hS : KWMinimumTarget.ScalarData d) (hdp : 0 < dp) (hdpa : dp ≤ d.a/4)
    (heta : 0 ≤ eta) (hguard : eta + 2*dp/d.a ≤ 1/2)
    (hF : FBound d j (2*dp) eta) (q : Point) (hy : 0 < q.2.2)
    (hR : Rp (KWTargetApproximation.center d j) q < dp) :
    ∀ z ∈ Metric.closedBall (0 : Space) 1,
      |(rescale (hKnot d j) q (q.2.2/4) ∘ coords) z| ≤ eta + 2*dp/d.a := by
  intro z hz
  have hn : KWNamed454.enorm (coords z) ≤ 1 := by
    rw [enorm_coords]
    simpa using hz
  obtain ⟨_, hs, _, hr⟩ := ball_geometry (KWTargetApproximation.center d j) dp q (coords z) hy hR hn
  exact hKnot_C0_474 d j dp eta ha hS hdp hdpa heta hguard hF _ hs hr

theorem C2_space (f : Point → ℝ)
    (hf : ∃ U : Set Point, IsOpen U ∧ {z | KWNamed454.enorm z ≤ 1} ⊆ U ∧ ContDiffOn ℝ 2 f U) :
    ∃ V : Set Space, IsOpen V ∧ Metric.closedBall 0 1 ⊆ V ∧ ContDiffOn ℝ 2 (f ∘ coords) V := by
  obtain ⟨U, hU, hball, hdiff⟩ := hf
  refine ⟨coords ⁻¹' U, hU.preimage coords.continuous, ?_, ?_⟩
  · intro z hz
    apply hball
    change KWNamed454.enorm (coords z) ≤ 1
    rw [enorm_coords]
    simpa using hz
  · exact hdiff.comp coords.contDiff.contDiffOn (fun _ hz => hz)
end KWIdent482
