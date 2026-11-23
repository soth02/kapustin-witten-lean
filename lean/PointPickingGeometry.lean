import HolderCutoffGeometry
import Mathlib.Topology.Order.Compact

/-! Actual compact point picking in the Euclidean four-ball. The scalar f
is intended to be the norm of the full Euclidean field, not one component. -/
set_option autoImplicit false
noncomputable section
namespace KWPointPicking
open KWTargetPerturbation KWA3EuclideanCoordinates KWA3HeightForcingLp
open KWHolderCutoffGeometry Set Metric

def clearance (p : Point) : ℝ := (3/16:ℝ)-euclideanNorm p

theorem clearance_continuous : Continuous clearance :=
  continuous_const.sub euclidean_norm_continuous

theorem zero_mem_middle : (0:Point)∈middleClosedBall := by
  change ‖(WithLp.equiv 2 Point).symm (0:Point)‖≤(3/16:ℝ)
  norm_num

theorem clearance_zero : clearance (0:Point)=(3/16:ℝ) := by
  simp [clearance,euclideanNorm]

theorem clearance_bounds (p : Point) (hp : p∈middleClosedBall) :
    0≤clearance p ∧ clearance p≤(3/16:ℝ) := by
  constructor
  · exact sub_nonneg.mpr hp
  · exact sub_le_self _ (norm_nonneg _)

theorem euclidean_norm_triangle (p q : Point) :
    euclideanNorm q≤euclideanNorm p+euclideanNorm (q-p) := by
  have he : (WithLp.equiv 2 Point).symm q=
      (WithLp.equiv 2 Point).symm p+(WithLp.equiv 2 Point).symm (q-p) := by
    ext i
    change q i=p i+(q i-p i)
    ring
  unfold euclideanNorm
  rw [he]
  exact norm_add_le _ _

theorem exists_weighted_maximum (f : Point→ℝ)
    (hf : ContinuousOn f normalizedBall) :
    ∃p∈middleClosedBall,
      (3/16:ℝ)*f 0≤clearance p*f p ∧
      ∀q∈middleClosedBall,clearance q*f q≤clearance p*f p := by
  have hc : ContinuousOn (fun p=>clearance p*f p) middleClosedBall :=
    clearance_continuous.continuousOn.mul (hf.mono middle_subset_normalized)
  obtain ⟨p,hp,hmax⟩ := middle_closed_compact.exists_isMaxOn ⟨0,zero_mem_middle⟩ hc
  refine ⟨p,hp,?_,hmax⟩
  have hz : clearance 0*f 0≤clearance p*f p := hmax zero_mem_middle
  simpa only [clearance_zero] using hz

theorem local_maximum_bound (f : Point→ℝ)
    (hn : ∀q∈normalizedBall,0≤f q) (p : Point) (_hp : p∈middleClosedBall)
    (hd : 0<clearance p)
    (hm : ∀q∈middleClosedBall,clearance q*f q≤clearance p*f p)
    (r : ℝ) (hr : 0<r) (hrd : r≤clearance p/2)
    (q : Point) (hq : q∈euclideanBall p r) :
    q∈normalizedBall ∧ clearance p/2≤clearance q ∧ f q≤2*f p := by
  have hqp : euclideanNorm (q-p)<r := hq
  have hnorm : euclideanNorm q<euclideanNorm p+r :=
    lt_of_le_of_lt (euclidean_norm_triangle p q) (add_lt_add_left hqp _)
  have hdist : euclideanNorm p+clearance p=(3/16:ℝ) := by
    unfold clearance
    ring
  have hqm : q∈middleClosedBall := by
    change euclideanNorm q≤(3/16:ℝ)
    linarith
  have hqn : q∈normalizedBall := middle_subset_normalized hqm
  have hclear : clearance p/2≤clearance q := by
    unfold clearance at *
    linarith
  have hprod := (mul_le_mul_of_nonneg_right hclear (hn q hqn)).trans (hm q hqm)
  have hb : f q≤2*f p := by
    nlinarith
  exact ⟨hqn,hclear,hb⟩

theorem exists_positive_weighted_maximum (f : Point→ℝ)
    (hf : ContinuousOn f normalizedBall)
    (hn : ∀q∈normalizedBall,0≤f q) (hzero : 0<f 0) :
    ∃p∈middleClosedBall,
      0<clearance p ∧ clearance p≤(3/16:ℝ) ∧ 0<f p ∧
      (3/16:ℝ)*f 0≤clearance p*f p ∧
      (∀q∈middleClosedBall,clearance q*f q≤clearance p*f p) ∧
      ∀ r : ℝ, 0 < r → r ≤ clearance p/2 → ∀ q ∈ euclideanBall p r,
        q∈normalizedBall ∧ clearance p/2≤clearance q ∧ f q≤2*f p := by
  obtain ⟨p,hp,hzero_le,hmax⟩ := exists_weighted_maximum f hf
  have hprod : 0<clearance p*f p :=
    lt_of_lt_of_le (mul_pos (by norm_num) hzero) hzero_le
  have hd0 := (clearance_bounds p hp).1
  have hfp0 := hn p (middle_subset_normalized hp)
  have hd : 0<clearance p := by nlinarith
  have hfp : 0<f p := by nlinarith
  exact ⟨p,hp,hd,(clearance_bounds p hp).2,hfp,hzero_le,hmax,
    fun r hr hrd q hq=>local_maximum_bound f hn p hp hd hmax r hr hrd q hq⟩

theorem zero_weighted_maximum_center (f : Point→ℝ)
    (hn : 0≤f 0) (p : Point)
    (hzero_le : (3/16:ℝ)*f 0≤clearance p*f p)
    (hmax_zero : clearance p*f p=0) : f 0=0 := by
  rw [hmax_zero] at hzero_le
  linarith

end KWPointPicking
