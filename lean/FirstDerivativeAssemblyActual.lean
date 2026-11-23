import FirstDerivativeAssemblyContact
import RegularizedPotentialDerivativeCentered
import KernelDerivativeCenteredLimit
import LocalizedWeakSourceNeighborhood

noncomputable section
set_option autoImplicit false
namespace KWFirstDerivativeAssembly
open KWTargetPerturbation KWDiracKernel KWKernelL8Potential KWKernelDerivativeMean KWKernelDerivativeFar
open KWHolderCenteredMajorant KWKernelDerivativeCentered KWRegularizedPotentialDerivative
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

theorem uniformly_punctured {F : ℝ → Point → ℝ} {f : Point → ℝ}
    (h : TendstoUniformly F f (𝓝 (0:ℝ))) : TendstoUniformly F f (𝓝[≠] (0:ℝ)) :=
  fun u hu => nhdsWithin_le_nhds (h u hu)

theorem actual_coordinate_tendstoUniformly (alpha R delta A M : ℝ)
    (ha : 0<alpha) (ha1 : alpha<1) (hR : 0≤R) (hd : 0<delta) (hA : 0≤A) (hM : 0≤M)
    (eta g : Point → ℝ) (he : ContDiff ℝ ∞ eta) (hec : HasCompactSupport eta)
    (hgc : Continuous g) (hgs : HasCompactSupport g)
    (heta : ∀z,|eta z|≤A) (hetac : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (ball (0:Point) delta))
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha)
    (hs : Function.support eta⊆ball (0:Point) R) (i : Fin 4) (r c : Fin 8) :
    TendstoUniformly (fun epsilon x => coordDeriv (potential epsilon r c g) x i)
      (singularCoordinate eta g r c i) (𝓝[≠] (0:ℝ)) := by
  have hg1 : Integrable g volume := hgc.integrable_of_hasCompactSupport hgs
  have hcenter := uniformly_punctured (centered_integral_tendstoUniformly alpha R A M ha ha1 hR hA hM
    eta g he.continuous hgc heta hg hs i r c)
  have hfar := uniformly_punctured (far_derivative_tendstoUniformly A delta hA hd eta g he.continuous hgc hg1
    hetac hp i r c)
  have hcontact := contact_product_tendstoUniformly eta g he hec hgc hgs i r c
  have hsum := (hcenter.add hfar).add hcontact
  have heq : (fun epsilon x => centeredIntegral epsilon i r c eta g x +
      farDerivative epsilon eta g i r c x + mean epsilon eta i r c * g x) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun epsilon x => coordDeriv (potential epsilon r c g) x i) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon heps
    funext x
    exact (potential_coordinate_centered epsilon heps r c g hg1 hgs x i eta he hec).symm
  exact (tendstoUniformly_congr heq).mp hsum

theorem actual_singular_hasFDerivAt (alpha R delta A M : ℝ)
    (ha : 0<alpha) (ha1 : alpha<1) (hR : 0≤R) (hd : 0<delta) (hA : 0≤A) (hM : 0≤M)
    (eta g : Point → ℝ) (he : ContDiff ℝ ∞ eta) (hec : HasCompactSupport eta)
    (hgc : Continuous g) (hgs : HasCompactSupport g)
    (heta : ∀z,|eta z|≤A) (hetac : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (ball (0:Point) delta))
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha)
    (hs : Function.support eta⊆ball (0:Point) R) (r c : Fin 8) (x : Point) :
    HasFDerivAt (potential 0 r c g) (singularDerivative eta g r c x) x := by
  exact singular_hasFDerivAt_of_coordinate_limits r c g
    (hgc.integrable_of_hasCompactSupport hgs) hgs (hgc.memLp_of_hasCompactSupport hgs)
    (singularCoordinate eta g r c)
    (fun i => actual_coordinate_tendstoUniformly alpha R delta A M ha ha1 hR hd hA hM
      eta g he hec hgc hgs heta hetac hp hg hs i r c) x

theorem actual_singular_C1 (alpha R delta A M : ℝ)
    (ha : 0<alpha) (ha1 : alpha<1) (hR : 0≤R) (hd : 0<delta) (hA : 0≤A) (hM : 0≤M)
    (eta g : Point → ℝ) (he : ContDiff ℝ ∞ eta) (hec : HasCompactSupport eta)
    (hgc : Continuous g) (hgs : HasCompactSupport g)
    (heta : ∀z,|eta z|≤A) (hetac : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (ball (0:Point) delta))
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha)
    (hs : Function.support eta⊆ball (0:Point) R) (r c : Fin 8) :
    ContDiff ℝ 1 (potential 0 r c g) := by
  exact singular_C1_of_coordinate_limits r c g
    (hgc.integrable_of_hasCompactSupport hgs) hgs (hgc.memLp_of_hasCompactSupport hgs)
    (singularCoordinate eta g r c)
    (fun i => actual_coordinate_tendstoUniformly alpha R delta A M ha ha1 hR hd hA hM
      eta g he hec hgc hgs heta hetac hp hg hs i r c)

/-- One actual derivative is gained from a compact globally Hölder source.
The fixed cutoff, all integral bounds and all uniform convergence obligations
are constructed inside the proof; no derivative of the source is assumed. -/
theorem compact_holder_potential_C1 (alpha M : ℝ) (ha : 0<alpha) (ha1 : alpha<1)
    (hM : 0≤M) (g : Point → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha) (r c : Fin 8) :
    ContDiff ℝ 1 (potential 0 r c g) := by
  obtain ⟨eta,W,he,hec,hs,hWo,hW0,_,hp,hb⟩ :=
    KWLocalizedWeakSource.smooth_plateau_inside (0:Point) (ball (0:Point) 1)
      (ball_mem_nhds _ (by norm_num))
  obtain ⟨delta,hd,hdW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hW0)
  apply actual_singular_C1 alpha 1 delta 1 M ha ha1 (by norm_num) hd (by norm_num) hM
    eta g he hec hgc hgs
  · intro z
    rw [abs_of_nonneg (hb z).1]
    exact (hb z).2
  · intro z
    rw [abs_of_nonneg (sub_nonneg.mpr (hb z).2)]
    linarith [(hb z).1]
  · intro z hz
    exact hp z (hdW hz)
  · exact hg
  · exact (subset_tsupport eta).trans hs

end KWFirstDerivativeAssembly
