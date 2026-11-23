import LocalC0Cutoff

/-! Uniform actual cutoff derivative bounds and its inner derivative-free ball.
No prescribed jet is substituted for the derivative of the cutoff. -/
set_option autoImplicit false
noncomputable section
namespace KWLocalC0Cutoff
open KWTargetPerturbation KWA3StaticCommutator KWHolderCutoffGeometry
open KWHolderCutoffBound KWA3OrdinaryPatchCutoff KWA3EuclideanCoordinates
open KWA3HeightForcingLp KWA3LinearHolder
open KWStaticKWDerivatives (coordDeriv)
open KWA3SmoothCoreTools (coordDeriv_eq_fderiv_at)
open Set Filter Metric
open scoped ContDiff Topology

theorem euclidean_ball_open (a : Point) (r : ℝ) : IsOpen (euclideanBall a r) :=
  isOpen_lt (euclidean_norm_continuous.comp (continuous_id.sub continuous_const)) continuous_const

theorem scaled_gradient_zero_inner (chi : Point→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (ho : ∀p∈innerBall,chi p=1)
    (a : Point) (r : ℝ) (hr : 0<r) (p : Point) (hp : p∈euclideanBall a (r/2)) :
    cutoffGradient (scaledCutoff chi a r) p=0 := by
  have he : scaledCutoff chi a r =ᶠ[𝓝 p] (fun _=>1) := by
    filter_upwards [(euclidean_ball_open a (r/2)).mem_nhds hp] with q hq
    exact scaled_one chi ho a r hr q hq
  ext i
  change coordDeriv (scaledCutoff chi a r) p i=0
  rw [coordDeriv_eq_fderiv_at _ _ _ ((scaled_smooth chi hc a r).differentiable (by simp) p),
    he.fderiv_eq]
  simp

theorem scaled_gradient_annulus (chi : Point→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hs : tsupport chi⊆normalizedBall) (ho : ∀p∈innerBall,chi p=1)
    (a : Point) (r : ℝ) (hr : 0<r) (p : Point)
    (hp : cutoffGradient (scaledCutoff chi a r) p≠0) :
    p∈euclideanBall a r ∧ r/2≤euclideanNorm (p-a) := by
  have hts : p∈tsupport (scaledCutoff chi a r) := by
    by_contra hn
    exact hp (cutoff_gradient_zero _ (scaled_smooth chi hc a r) p hn)
  refine ⟨scaled_support chi hs a r hr hts,?_⟩
  by_contra hn
  exact hp (scaled_gradient_zero_inner chi hc ho a r hr p (lt_of_not_ge hn))

theorem scaled_value_bound (chi : Point→ℝ) (B : ℝ)
    (hb : ∀p,‖chi p‖≤B) (a : Point) (r : ℝ) (p : Point) :
    ‖scaledCutoff chi a r p‖≤B := hb _

theorem scaled_gradient_bound (chi : Point→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (J : ℝ) (hJ : 0≤J)
    (hj : ∀p,‖cutoffGradient chi p‖≤J) (a : Point) (r : ℝ) (hr : 0<r) (p : Point) :
    ‖cutoffGradient (scaledCutoff chi a r) p‖≤J/r := by
  rw [scaled_gradient chi hc,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity : 0<4*r))]
  calc
    _ ≤ (4*r)⁻¹ * J := mul_le_mul_of_nonneg_left (hj _) (by positivity)
    _ = J/(4*r) := by rw [div_eq_mul_inv,mul_comm]
    _ ≤ J/r := div_le_div_of_nonneg_left hJ hr (by linarith)

theorem exists_fixed_cutoff_bounds : ∃chi : Point→ℝ,∃B J : ℝ,
    0≤B ∧ 0≤J ∧ ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧
    tsupport chi⊆normalizedBall ∧ (∀p∈innerBall,chi p=1) ∧
    (∀p,‖chi p‖≤B) ∧ (∀p,‖cutoffGradient chi p‖≤J) := by
  obtain ⟨chi,hc,hcomp,hs,ho⟩ := exists_cutoff
  obtain ⟨B,hB⟩ := hc.continuous.bounded_above_of_compact_support hcomp
  obtain ⟨J,hJ⟩ := (cutoff_gradient_smooth chi hc).continuous.bounded_above_of_compact_support
    (cutoff_gradient_compact chi hc hcomp)
  exact ⟨chi,B,J,(norm_nonneg (chi 0)).trans (hB 0),
    (norm_nonneg (cutoffGradient chi 0)).trans (hJ 0),hc,hs,ho,hB,hJ⟩

end KWLocalC0Cutoff
