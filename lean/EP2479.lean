import Slice479
import Real479
set_option autoImplicit false
namespace KWEP2479
open KWCoordinateLaplacian KWMinimumTarget KWTargetApproximation

theorem ep2_real (x w y a h : Real) (hy : 0 < y)
    (ha : a^2 <= x^2+w^2+y^2) (hh : |h| <= 1/2) :
    |((x^2+w^2)^2 - ((x^2+w^2)^2-2*a^2*(x^2-w^2)+a^4)*Real.exp (-2*h)) /
      (x^2+w^2+4/3*y^2)^2| <= 6*|h|+9*a^2/(x^2+w^2+y^2) := by
  apply ep2_algebra
  · positivity
  · nlinarith [sq_nonneg y]
  · positivity
  · nlinarith [sq_nonneg y]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg w, sq_nonneg y]
  · exact ha
  · exact hh

theorem E_P2_point (d : Data) (hs : ScalarSmooth d) (hS : S1 d) (p : Point)
    (hy : 0 < p.2.2) (ha : d.a^2 <= p.1^2+p.2.1^2+p.2.2^2)
    (hh : |diff d p| <= 1/2) :
    p.2.2^2 * |laplacian (diff d) p| <= 6*|diff d p| + 9*d.a^2/(p.1^2+p.2.1^2+p.2.2^2) := by
  have hq : 0 < p.1^2+p.2.1^2+4/3*p.2.2^2 := by positivity
  have hg : 0 < p.2.2*(p.1^2+p.2.1^2+4/3*p.2.2^2) := mul_pos hy hq
  have he : Real.exp (-2*model p) = 1/(p.2.2*(p.1^2+p.2.1^2+4/3*p.2.2^2))^2 := by
    exact KWLogResidual.exp_neg_two_log _ hg
  have hid (N : Real) : p.2.2^2 * (Real.exp (-2*model p)*N) =
      N/(p.1^2+p.2.1^2+4/3*p.2.2^2)^2 := by
    rw [he]
    field_simp [ne_of_gt hy, ne_of_gt hq]
    <;> ring
  rw [E_P1 d hs hS p hy, ← abs_of_nonneg (sq_nonneg p.2.2), ← abs_mul, hid]
  simpa only [abs_of_nonneg (sq_nonneg p.2.2)] using ep2_real _ _ _ _ _ hy ha hh

theorem diff_insert (d : Data) (z : KWA3StaticSlices.SpatialPoint) :
    diff d (z 0,z 1,z 2) = U d (KWA3StaticSlices.insertTime 0 z) -
      KWEnergyStepC3H2Model315.U2 (KWA3StaticSlices.insertTime 0 z) := rfl

theorem E_P2 (d : Data) (hs : ScalarSmooth d) (hS : S1 d) (z : KWA3StaticSlices.SpatialPoint)
    (ha : 0 < d.a) (hy : 0 < z 2) (har : d.a <= KWEnergyStepC3S7Lean246.rad z)
    (hh : |U d (KWA3StaticSlices.insertTime 0 z) - KWEnergyStepC3H2Model315.U2 (KWA3StaticSlices.insertTime 0 z)| <= 1/2) :
    (z 2)^2 * |laplacian (diff d) (z 0,z 1,z 2)| <=
      6*|U d (KWA3StaticSlices.insertTime 0 z) - KWEnergyStepC3H2Model315.U2 (KWA3StaticSlices.insertTime 0 z)| +
        9*d.a^2/(KWEnergyStepC3S7Lean246.rad z)^2 := by
  have hr : (KWEnergyStepC3S7Lean246.rad z)^2 = z 0^2+z 1^2+z 2^2 :=
    Real.sq_sqrt (by positivity)
  have ha2 : d.a^2 <= z 0^2+z 1^2+z 2^2 := by
    rw [← hr]
    exact sq_le_sq' (by linarith) har
  simpa only [diff_insert, hr] using E_P2_point d hs hS (z 0,z 1,z 2) hy ha2 (by simpa only [diff_insert] using hh)
end KWEP2479
