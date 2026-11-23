import Input1EulerRay076
import Input1SphereProduct
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff
namespace Input1Sphere2A075

theorem sum_nabla_W (lambda : ℝ) (G : Space → V)
    (hG : ContDiffOn ℝ ∞ G {x : Space | 0 < x 2})
    (hhom : ∀ c : ℝ, 0 < c → ∀ y : Space, 0 < y 2 → G (c • y) = c ^ (-lambda) • G y)
    (p : Space) (hp : 0 < p 2) :
    ∑ j : Fin 3, nablaCartesian (fun x : Space => nablaCartesian G x j + (lambda * x j) • G x) p j =
      ∑ u : Fin 3, nablaCartesian (fun x : Space => nablaCartesian G x u) p u +
        (3 * lambda - lambda ^ 2) • G p := by
  have hg := hG.contDiffAt ((isOpen_lt continuous_const
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hp)
  have hd := hg.differentiableAt (by simp)
  have hr := Input1EulerCov074.euler_cov lambda G p hd (fun c hc => hhom c hc p hp)
  have each (j : Fin 3) :
      nablaCartesian (fun x : Space => nablaCartesian G x j + (lambda * x j) • G x) p j =
      nablaCartesian (fun x => nablaCartesian G x j) p j +
      (lambda • (p j • nablaCartesian G p j) + lambda • G p) := by
    rw [Input1StepANablaXi066.nabla_add (fun x => nablaCartesian G x j) (fun x : Space => (lambda * x j) • G x) p j (Input1SphereProduct.nabla_diff G p hp hg j)
      (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.const_mul lambda).smul hd),
      Input1SphereProduct.nabla_coordinate lambda G p hd j, smul_smul]
  simp_rw [each]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hr]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ (3 : ℕ) (G p), smul_smul]
  rw [← add_smul]
  congr 1
  ring

end Input1Sphere2A075
#print axioms Input1Sphere2A075.sum_nabla_W
