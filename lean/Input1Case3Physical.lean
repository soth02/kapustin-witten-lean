import Input1Case3Embedding
import Input1Case3Equation
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepAProjection Input1CapExtension
open Input1Case3Rows Input1Case3Calculus Input1Case3First
open scoped ContDiff Topology
namespace Input1Case3Physical

theorem equation (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0) (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    Input1PuncturedEnergy.CartesianEquation (G psi) := by
  let u := qfun psi
  have smoothU (q : Space) (hq : q ∈ domain) : ContDiffAt ℝ ∞ u q :=
    smooth_at psi q (hs.contDiffAt (posNhds q hq.1)) (Input1Case2Embedding.nz q hq)
  intro q hq
  have hg (j : Fin 3) : (fun y => nablaCartesian (G psi) y j) =ᶠ[𝓝 q] fun y => embed (cov j u y) := by
    filter_upwards [Input1Case2Embedding.domain_near q hq] with y hy
    exact nabla_embed u y ((smoothU y hy).differentiableAt (by simp)) j
  have twice (j : Fin 3) : nablaCartesian (fun y => nablaCartesian (G psi) y j) q j =
      embed (cov j (cov j u) q) := by
    have eqG : nablaCartesian (fun y => nablaCartesian (G psi) y j) q j =
        nablaCartesian (fun y => embed (cov j u y)) q j := by
      change fderiv ℝ (fun y => nablaCartesian (G psi) y j) q (sigma j) + _ =
          fderiv ℝ (fun y => embed (cov j u y)) q (sigma j) + _
      rw [(hg j).fderiv_eq,(hg j).self_of_nhds]
    rw [eqG]
    exact nabla_embed _ _ (cov_diff (smoothU q hq) j ((Input1Case3Curvature.A_diff q hq.1 j).const_mul _)) _
  change _ = Input1QuotientPotential.potential q (embed (u q))
  simp only [twice,← map_sum,model_action]
  exact congrArg embed (Input1Case3Equation.residual psi hs hXi hP q hq.1 (Input1Case2Embedding.nz q hq))

end Input1Case3Physical
