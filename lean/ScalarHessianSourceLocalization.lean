import ScalarHessianConsumerLocalization
import ScalarHessianConsumerCommutation
import NewtonCancellationCutoff

/-! The original local scalar equation supplies the globally smooth source
used by the centered cancellation integral, by a second fixed cutoff. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs
open KWA3ScalarForcingHolder (scalarBall)
open KWNewtonCancellation (scalarBox)
open Set Metric Filter
open scoped ContDiff Topology

theorem laplacian_congr_near (f g : Spatial→ℝ) (z : Spatial)
    (he : f =ᶠ[𝓝 z] g) : laplacian f z=laplacian g z := by
  simp only [laplacian,hessian_congr_near f g z he]

theorem scalar_source_localization (chi psi : Spatial→ℝ)
    (hp : ContDiff ℝ (∞ : WithTop ℕ∞) psi) (hpc : HasCompactSupport psi)
    (hps : tsupport psi⊆scalarBall) (hp1 : ∀z∈ball (0:Spatial) (3/16),psi z=1)
    (hcs : tsupport chi⊆ball (0:Spatial) (3/16))
    (f g : Spatial→ℝ) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall)
    (hPDE : ∀z∈scalarBall,laplacian f z=g z) (A F : ℝ)
    (hValue : ∀z∈scalarBall,|f z|≤A) (hSource : ∀z∈scalarBall,|g z|≤F)
    (hHolder : ∀z∈scalarBall,∀w∈scalarBall,|g z-g w|≤F*(dist z w)^(1/3:ℝ)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z=>psi z*f z) ∧
    HasCompactSupport (fun z=>psi z*f z) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) (laplacian (fun z=>psi z*f z)) ∧
    EqOn (fun z=>psi z*f z) f (ball 0 (3/16)) ∧
    EqOn (laplacian (fun z=>psi z*f z)) g (ball 0 (3/16)) ∧
    (∀z∈tsupport chi,|psi z*f z|≤A) ∧
    (∀z∈scalarBox (3/16),
      |laplacian (fun w=>psi w*f w) z-laplacian (fun w=>psi w*f w) 0|≤
        F*‖z‖^(1/3:ℝ)) ∧
    |laplacian (fun z=>psi z*f z) 0|≤F ∧
    (∀i j : Fin 3,hessian (fun z=>psi z*f z) 0 i j=hessian f 0 i j) := by
  have hsub : ball (0:Spatial) (3/16:ℝ)⊆scalarBall :=
    ball_subset_ball (by norm_num)
  have hzero : (0:Spatial)∈ball 0 (3/16:ℝ) := by simp
  have heq : EqOn (fun z=>psi z*f z) f (ball 0 (3/16:ℝ)) := by
    intro z hz
    change psi z*f z=f z
    rw [hp1 z hz,one_mul]
  have hnear (z : Spatial) (hz : z∈ball 0 (3/16:ℝ)) :
      (fun w=>psi w*f w) =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact heq hw
  have heqL : EqOn (laplacian (fun z=>psi z*f z)) g (ball 0 (3/16:ℝ)) := by
    intro z hz
    rw [laplacian_congr_near _ _ z (hnear z hz),hPDE z (hsub hz)]
  have hsm := scalar_localized_smooth scalarBall isOpen_ball psi f hp hps hf
  refine ⟨hsm,scalar_localized_compact psi f hpc,laplacian_smooth _ hsm,heq,heqL,?_,?_,?_,?_⟩
  · intro z hz
    rw [hp1 z (hcs hz),one_mul]
    exact hValue z (hsub (hcs hz))
  · intro z hz
    rw [heqL hz,heqL hzero]
    simpa only [dist_zero_right] using hHolder z (hsub hz) 0 (hsub hzero)
  · rw [heqL hzero]
    exact hSource 0 (hsub hzero)
  · intro i j
    exact hessian_congr_near _ _ 0 (hnear 0 hzero) i j

end KWScalarHessianConsumer
