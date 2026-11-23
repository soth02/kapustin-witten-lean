import KerRealSubharmonicReconstruction1153
import KerRealSubharmonicCore1153

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixSourceBound220
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWTargetApproximation KerRealSubharmonicCalculus1153

theorem roots_potential220 (d : Data) (z : SpatialPoint) :
    KWPolynomialKWReconstruction.potential (roots d) (z 0, z 1, z 2) =
      (polyP d z) ^ 2 + (polyQ z) ^ 2 := by
  unfold KWPolynomialKWReconstruction.potential KWPhysicalJetGeometry.planarPotential roots
  change (∏ i : Fin 2, ((z 0 - [(d.a, (0 : ℝ)), (-d.a, 0)][i.val].1)^2 +
    (z 1 - [(d.a, (0 : ℝ)), (-d.a, 0)][i.val].2)^2)) = _
  rw [Fin.prod_univ_two]
  simp [polyP, polyQ]
  <;> ring

theorem exp_weight220 (d : Data) (z : SpatialPoint) :
    Real.exp (-2 * u d z) = ((weight d z)⁻¹)^2 := by
  have hw : weight d z = Real.exp (u d z) := rfl
  rw [hw, ← Real.exp_neg, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem odd6_source_eq220 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    D 0 (fun p => -g d 0 p) z + D 1 (fun p => -g d 1 p) z + D 2 (fun p => -g d 2 p) z =
      ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2) := by
  have hV : (D 0 (g d 0) z + D 1 (g d 1) z + D 2 (g d 2) z) +
      KWPolynomialKWReconstruction.potential (roots d) (z 0,z 1,z 2) *
        Real.exp (-2*u d z) = 0 := by
    rw [D_congr _ _ (fun x hx => g_eq_D d hs 0 x hx) 0 z hz,
      D_congr _ _ (fun x hx => g_eq_D d hs 1 x hx) 1 z hz,
      D_congr _ _ (fun x hx => g_eq_D d hs 2 x hx) 2 z hz,
      ← laplacian_D1153 (u d) (u_smooth d hs) z hz]
    exact hs.2.1 (z 0,z 1,z 2) hz
  rw [roots_potential220, exp_weight220] at hV
  rw [D_neg, D_neg, D_neg]
  linarith

theorem odd6_source_bound220 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    D 0 (fun p => -g d 0 p) z + D 1 (fun p => -g d 1 p) z + D 2 (fun p => -g d 2 p) z ≤
      2 * ((weight d z)⁻¹) ^ 2 * ((polyP d z) ^ 2 + (polyQ z) ^ 2) := by
  rw [odd6_source_eq220 d hs z hz]
  have h := mul_nonneg (sq_nonneg ((weight d z)⁻¹))
    (add_nonneg (sq_nonneg (polyP d z)) (sq_nonneg (polyQ z)))
  nlinarith

end KerRealOddSixSourceBound220
