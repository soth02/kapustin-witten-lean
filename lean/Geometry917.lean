import Main685
import A3StaticSlices
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace KerRealP7InteriorGradient915
open KWA3StaticSlices
open scoped BigOperators ContDiff RealInnerProductSpace

noncomputable def ball908 (c : SpatialPoint) (R : ℝ) : Set SpatialPoint :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j-c j)^2) < R^2}
noncomputable def lap908 (b : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, spatialCoordDeriv (fun q => spatialCoordDeriv b q j) z j
noncomputable def gradSq908 (b : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, (spatialCoordDeriv b z j)^2

abbrev E := KWP7Ball459.Space
noncomputable def iota : E ≃L[ℝ] SpatialPoint := EuclideanSpace.equiv (Fin 3) ℝ
noncomputable def transport (z : SpatialPoint) (r : ℝ) (x : E) : SpatialPoint :=
  z + r • iota x

theorem iota_axis (j : Fin 3) : iota (KWP7Ball459.axis j) = Pi.single j 1 := rfl

theorem ball908_iff (c q : SpatialPoint) {R : ℝ} (hR : 0 < R) :
    q ∈ ball908 c R ↔ dist (iota.symm q) (iota.symm c) < R := by
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]
  change (0 < R ∧ (∑ j : Fin 3, (q j - c j)^2) < R^2) ↔
    Real.sqrt (∑ j : Fin 3, (q j - c j)^2) < R
  rw [Real.sqrt_lt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR.le]
  simp [hR]

theorem isOpen_ball908 (c : SpatialPoint) (R : ℝ) : IsOpen (ball908 c R) := by
  by_cases hR : 0 < R
  · have he : ball908 c R = iota.symm ⁻¹' Metric.ball (iota.symm c) R := by
      ext q
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_comm] using ball908_iff c q hR
    rw [he]
    exact Metric.isOpen_ball.preimage iota.symm.continuous
  · have he : ball908 c R = ∅ := by ext q; simp [ball908, hR]
    rw [he]; exact isOpen_empty

theorem transport_zero (z : SpatialPoint) (r : ℝ) : transport z r 0 = z := by
  simp [transport]

theorem transport_contDiff (z : SpatialPoint) (r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (transport z r) := by
  exact contDiff_const.add (iota.contDiff.const_smul r)

theorem closedBall_transport {c z : SpatialPoint} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ ball908 c (R/2)) :
    Metric.closedBall (0 : E) 1 ⊆ (transport z (R/2)) ⁻¹' ball908 c R := by
  intro x hx
  have hr : 0 < R/2 := by positivity
  have hz' := (ball908_iff c z hr).mp hz
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  apply (ball908_iff c _ hR).mpr
  have ht : iota.symm (transport z (R/2) x) = iota.symm z + (R/2) • x := by
    simp [transport]
  rw [ht, dist_eq_norm]
  have he : iota.symm z + (R/2) • x - iota.symm c =
      (iota.symm z - iota.symm c) + (R/2) • x := by abel
  rw [he]
  have hn : ‖(R/2) • x‖ ≤ R/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  have hd : ‖iota.symm z - iota.symm c‖ < R/2 := by
    simpa only [dist_eq_norm] using hz'
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem spatialCoordDeriv_fderiv {b : SpatialPoint → ℝ} {q : SpatialPoint}
    (hb : DifferentiableAt ℝ b q) (j : Fin 3) :
    spatialCoordDeriv b q j = fderiv ℝ b q (Pi.single j 1) := by
  have hb' : HasFDerivAt b (fderiv ℝ b q) (Function.update q j (q j)) := by
    simpa using hb.hasFDerivAt
  have h : HasDerivAt (fun s : ℝ => b (Function.update q j s))
      (fderiv ℝ b q (Pi.single j 1)) (q j) :=
    HasFDerivAt.comp_hasDerivAt (q j) hb' (hasDerivAt_update q j (q j))
  exact h.deriv

theorem euclidean_dual_norm (l : E →L[ℝ] ℝ) :
    ‖l‖ = Real.sqrt (∑ j : Fin 3, (l (KWP7Ball459.axis j))^2) := by
  let w := (InnerProductSpace.toDual ℝ E).symm l
  have hw : ‖w‖ = ‖l‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map l
  have hj (j : Fin 3) : l (KWP7Ball459.axis j) = w j := by
    have h := InnerProductSpace.toDual_symm_apply (x := KWP7Ball459.axis j) (y := l)
    have hv : @inner ℝ E _ w (KWP7Ball459.axis j) = w j := by
      simp only [KWP7Ball459.axis, EuclideanSpace.inner_single_right]
      simp
    exact h.symm.trans hv
  rw [← hw, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, hj]

end KerRealP7InteriorGradient915
