import Main691
import Main692
import Main693
import Main694
set_option autoImplicit false
noncomputable section
namespace KWHBarASM702
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWScalarEnd124
open scoped Topology

theorem l1a_vr : ∀ (a C : ℝ) (p : Point), 0 < p.2.2 → 0 < rad p.1 p.2.1 p.2.2 →
  SliceRegular (fun q : Point => u2 q.1 q.2.1 q.2.2 +
    (C / rad q.1 q.2.1 q.2.2 - 3*a^2 / rad q.1 q.2.1 q.2.2 ^ 2)) p ∧
  SliceRegular (fun q : Point => u2 q.1 q.2.1 q.2.2 -
    (C / rad q.1 q.2.1 q.2.2 - 3*a^2 / rad q.1 q.2.1 q.2.2 ^ 2)) p := fun a C p hy hr =>
  ⟨sliceRegular_add (KWHBarUR691.l1a_ur p hy) (KWHBarGR693.l1a_gr a C p hr),
   sliceRegular_sub (KWHBarUR691.l1a_ur p hy) (KWHBarGR693.l1a_gr a C p hr)⟩

theorem l1a_lap_vplus (a C : ℝ) (p : Point)
    (hy : 0 < p.2.2) (hr : 0 < rad p.1 p.2.1 p.2.2) :
    laplacian (fun q : Point => u2 q.1 q.2.1 q.2.2 +
      (C / rad q.1 q.2.1 q.2.2 - 3 * a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2)) p =
    -(p.1^2+p.2.1^2)^2 / (p.2.2*(p.1^2+p.2.1^2)+4*p.2.2^3/3)^2 +
      -6*a^2 / rad p.1 p.2.1 p.2.2 ^ 4 := by
  have h := laplacian_add (KWHBarUR691.l1a_ur p hy) (KWHBarGR693.l1a_gr a C p hr)
  rw [KWHBarDU692.l1a_du p hy, KWHBarDG694.l1a_dg a C p hr] at h
  exact h

theorem l1a_lap_vminus (a C : ℝ) (p : Point)
    (hy : 0 < p.2.2) (hr : 0 < rad p.1 p.2.1 p.2.2) :
    laplacian (fun q : Point => u2 q.1 q.2.1 q.2.2 -
      (C / rad q.1 q.2.1 q.2.2 - 3 * a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2)) p =
    -(p.1^2+p.2.1^2)^2 / (p.2.2*(p.1^2+p.2.1^2)+4*p.2.2^3/3)^2 -
      -6*a^2 / rad p.1 p.2.1 p.2.2 ^ 4 := by
  have h := laplacian_sub (KWHBarUR691.l1a_ur p hy) (KWHBarGR693.l1a_gr a C p hr)
  rw [KWHBarDU692.l1a_du p hy, KWHBarDG694.l1a_dg a C p hr] at h
  exact h

end KWHBarASM702
