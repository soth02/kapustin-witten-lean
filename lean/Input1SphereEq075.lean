import Input1NablaGerm074
import Input1EulerRay076
import Input1Sphere2A075
import Input1Sphere2B075
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff
namespace Input1SphereEq075

theorem sphere_operator (lambda : ℝ) (G : Space → V)
    (hG : ContDiffOn ℝ ∞ G {x : Space | 0 < x 2})
    (hhom : ∀ c : ℝ, 0 < c → ∀ y : Space, 0 < y 2 → G (c • y) = c ^ (-lambda) • G y)
    (eta : Core) (D : Fin 3 → Core) (hD : ∀ (j : Fin 3) (q : Sphere), (D j).val q = nablaS eta q j)
    (p : Sphere) (hp : 0 < p.val 2) (hloc : ∀ᶠ q in nhds p, eta.val q = G q.val) :
    ∑ j : Fin 3, nablaS (D j) p j =
      ∑ u : Fin 3, nablaCartesian (fun x : Space => nablaCartesian G x u) p.val u -
        (lambda * (lambda - 1)) • G p.val := by
  let W (j : Fin 3) (x : Space) := nablaCartesian G x j + (lambda * x j) • G x
  have hg (q : Sphere) (hq : 0 < q.val 2) := hG.contDiffAt ((isOpen_lt continuous_const
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hq)
  have hu : ∀ᶠ q : Sphere in nhds p, 0 < q.val 2 :=
    (isOpen_lt continuous_const (continuous_coordinate 2)).mem_nhds hp
  have hgerm (j : Fin 3) : ∀ᶠ q in nhds p, (D j).val q = W j q.val := by
    filter_upwards [hu, hloc.eventually_nhds] with q hq hqg
    have hd := (hg q hq).differentiableAt (by simp)
    rw [hD, Input1NablaGerm074.nablaS_germ eta G q j hd hqg,
      Input1EulerCov074.euler_fderiv lambda G q.val hd (fun c hc => hhom c hc q.val hq)]
    simp [W, smul_smul, mul_comm]
  have each (j : Fin 3) := Input1NablaGerm074.nablaS_germ (D j) (W j) p j
    (Input1SphereProduct.W_diff lambda G p.val hp (hg p hp) j) (hgerm j)
  simp_rw [each]
  rw [Finset.sum_sub_distrib]
  change (∑ j : Fin 3, nablaCartesian (fun x : Space => nablaCartesian G x j + (lambda * x j) • G x) p.val j) -
    (∑ j : Fin 3, p.val j • fderiv ℝ (fun x : Space => nablaCartesian G x j + (lambda * x j) • G x) p.val p.val) = _
  rw [Input1Sphere2A075.sum_nabla_W lambda G hG hhom p.val hp,
    Input1Sphere2B075.sum_radial_W lambda G hG hhom p.val hp (Input1AngularTrace061.unit_norm p)]
  rw [add_sub_assoc, ← sub_smul, sub_eq_add_neg _ ((lambda * (lambda - 1)) • G p.val), ← neg_smul]
  congr 2
  ring

end Input1SphereEq075
#print axioms Input1SphereEq075.sphere_operator
