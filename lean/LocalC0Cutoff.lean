import HolderCutoffBound
import A3CriticalGeometry

/-! Actual translated and scaled Euclidean cutoff, including its Jacobian.
The fixed cutoff is chosen once before the field, center and radius. -/
set_option autoImplicit false
noncomputable section
namespace KWLocalC0Cutoff
open KWTargetPerturbation KWA3StaticCommutator KWHolderCutoffGeometry
open KWHolderCutoffBound KWA3OrdinaryPatchCutoff KWA3EuclideanCoordinates
open KWA3HeightForcingLp KWA3LinearHolder KWA3CriticalGeometry
open KWStaticKWDerivatives (coordDeriv)
open KWA3SmoothCoreTools (coordDeriv_eq_fderiv_at)
open Set Filter Metric
open scoped ContDiff Topology

def recenter (a : Point) (r : ℝ) (p : Point) : Point := (4*r)⁻¹ • (p-a)
def scaledCutoff (chi : Point→ℝ) (a : Point) (r : ℝ) (p : Point) : ℝ :=
  chi (recenter a r p)

theorem recenter_smooth (a : Point) (r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (recenter a r) :=
  (contDiff_id.sub contDiff_const).const_smul _

theorem scaled_smooth (chi : Point→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (a : Point) (r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (scaledCutoff chi a r) :=
  hc.comp (recenter_smooth a r)

theorem recenter_derivative (a : Point) (r : ℝ) (p : Point) :
    HasFDerivAt (recenter a r) ((4*r)⁻¹ • ContinuousLinearMap.id ℝ Point) p := by
  simpa [recenter] using ((hasFDerivAt_id (𝕜:=ℝ) p).sub_const a).const_smul ((4*r)⁻¹)

theorem scaled_gradient (chi : Point→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (a : Point) (r : ℝ) (p : Point) :
    cutoffGradient (scaledCutoff chi a r) p =
      (4*r)⁻¹ • cutoffGradient chi (recenter a r p) := by
  ext i
  change coordDeriv (scaledCutoff chi a r) p i =
    (4*r)⁻¹ * coordDeriv chi (recenter a r p) i
  rw [coordDeriv_eq_fderiv_at _ _ _ ((scaled_smooth chi hc a r).differentiable (by simp) p),
    coordDeriv_eq_fderiv_at _ _ _ (hc.differentiable (by simp) _)]
  change (fderiv ℝ (chi ∘ recenter a r) p) _ = _
  rw [((hc.differentiable (by simp) _).hasFDerivAt.comp p (recenter_derivative a r p)).fderiv]
  simp

theorem recenter_norm (a : Point) (r : ℝ) (hr : 0<r) (p : Point) :
    euclideanNorm (recenter a r p) = (4*r)⁻¹ * euclideanNorm (p-a) := by
  change ‖(WithLp.equiv 2 Point).symm ((4*r)⁻¹ • (p-a))‖ = _
  rw [euclidean_smul_norm,abs_of_pos (inv_pos.mpr (by positivity : 0<4*r))]
  rfl

theorem scaled_support (chi : Point→ℝ) (hs : tsupport chi⊆normalizedBall)
    (a : Point) (r : ℝ) (hr : 0<r) :
    tsupport (scaledCutoff chi a r) ⊆ euclideanBall a r := by
  have hsub : tsupport (scaledCutoff chi a r) ⊆ (recenter a r) ⁻¹' tsupport chi := by
    apply closure_minimal
    · intro p hp
      exact subset_tsupport chi hp
    · exact (isClosed_tsupport chi).preimage (recenter_smooth a r).continuous
  intro p hp
  have hn := hs (hsub hp)
  change euclideanNorm (recenter a r p - 0) < (1/4:ℝ) at hn
  rw [sub_zero,recenter_norm a r hr p] at hn
  change euclideanNorm (p-a)<r
  have hpos : 0<4*r := by positivity
  have he : (4*r)*((4*r)⁻¹ * euclideanNorm (p-a))=euclideanNorm (p-a) := by
    field_simp
  nlinarith [mul_lt_mul_of_pos_left hn hpos]

theorem scaled_compact (chi : Point→ℝ) (hs : tsupport chi⊆normalizedBall)
    (a : Point) (r : ℝ) (hr : 0<r) : HasCompactSupport (scaledCutoff chi a r) :=
  (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _)
    ((scaled_support chi hs a r hr).trans ((euclideanBall_subset_ball a r).trans ball_subset_closedBall))

theorem scaled_one (chi : Point→ℝ) (ho : ∀p∈innerBall,chi p=1)
    (a : Point) (r : ℝ) (hr : 0<r) (p : Point) (hp : p∈euclideanBall a (r/2)) :
    scaledCutoff chi a r p=1 := by
  apply ho
  change euclideanNorm (recenter a r p-0)<(1/8:ℝ)
  rw [sub_zero,recenter_norm a r hr p]
  change euclideanNorm (p-a)<r/2 at hp
  have hpos : 0<(4*r)⁻¹ := inv_pos.mpr (by positivity)
  have he : (4*r)⁻¹ * (r/2)=(1/8:ℝ) := by field_simp; ring
  exact (mul_lt_mul_of_pos_left hp hpos).trans_eq he

end KWLocalC0Cutoff
