import KerRealJoinObjects796
import KerRealStep5RowA6S2Weight776
import KerRealLaplacianAlgebra912
set_option autoImplicit false
noncomputable section
namespace KerRealScalarLocalLaplacian912
open KWA3StaticSlices KWA3SliceCore KWSequential713 KWJoinObjects796 KWTargetApproximation
open scoped BigOperators
noncomputable def coordinateBall (c : SpatialPoint) (R : ℝ) : Set SpatialPoint :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j - c j)^2) < R^2}
noncomputable def scalarOnSlice (d : Data) (z : SpatialPoint) : ℝ :=
  U d (insertTime 0 z)
noncomputable def coordinateLaplacian (b : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, spatialCoordDeriv (fun q => spatialCoordDeriv b q j) z j

theorem nested_transport (f : KWCoordinateLaplacian.Point → ℝ) (z : SpatialPoint)
    (j : Fin 3) :
    spatialCoordDeriv (fun q => spatialCoordDeriv
      (fun v => KWScalarCoordinateBridge.liftSpatial f (insertTime 0 v)) q j) z j =
    KWStaticKWDerivatives.coordDeriv
      (fun p => KWStaticKWDerivatives.coordDeriv
        (KWScalarCoordinateBridge.liftSpatial f) p j.succ) (insertTime 0 z) j.succ := by
  simp_rw [spatial_derivative_restrict]
  exact spatial_derivative_restrict
    (fun p => KWStaticKWDerivatives.coordDeriv
      (KWScalarCoordinateBridge.liftSpatial f) p j.succ) 0 z j

theorem coordinate_transport (f : KWCoordinateLaplacian.Point → ℝ) (z : SpatialPoint) :
    coordinateLaplacian (fun v => KWScalarCoordinateBridge.liftSpatial f (insertTime 0 v)) z =
      KWCoordinateLaplacian.laplacian f (z 0, z 1, z 2) := by
  unfold coordinateLaplacian
  simp_rw [nested_transport]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ + (_ + _) = _
  have h := KWScalarCoordinateBridge.spatial_laplacian f (insertTime 0 z)
  change _ + _ + _ = KWCoordinateLaplacian.laplacian f (z 0,z 1,z 2) at h
  simpa only [add_assoc] using h

theorem ball_height (c z : SpatialPoint) (hc : c ∈ spatialH)
    (hz : z ∈ coordinateBall c (c 2 / 2)) : c 2 / 2 < z 2 := by
  have h := hz.2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change (z 0-c 0)^2+((z 1-c 1)^2+(z 2-c 2)^2) < (c 2/2)^2 at h
  change 0 < c 2 at hc
  nlinarith [sq_nonneg (z 0 - c 0), sq_nonneg (z 1 - c 1)]

theorem planar_product (a x w : ℝ) :
    KWPhysicalJetGeometry.planarPotential [(a,0),(-a,0)] x w =
      ((x-a)^2+w^2)*((x+a)^2+w^2) := by
  simp [KWPhysicalJetGeometry.planarPotential, Fin.prod_univ_succ]

theorem potential_bound (d : Data) (z : SpatialPoint) :
    0 ≤ KWPolynomialKWReconstruction.potential (roots d) (z 0,z 1,z 2) ∧
    KWPolynomialKWReconstruction.potential (roots d) (z 0,z 1,z 2) ≤
      (strandRadius d.a z * strandRadius (-d.a) z)^2 := by
  rw [KWPolynomialKWReconstruction.potential, roots, planar_product]
  constructor
  · positivity
  · have ha : 0 ≤ (z 0-d.a)^2+(z 1)^2 := by positivity
    have hb : 0 ≤ (z 0+d.a)^2+(z 1)^2 := by positivity
    have hr1 : (strandRadius d.a z)^2 = (z 0-d.a)^2+(z 1)^2+(z 2)^2 :=
      Real.sq_sqrt (by positivity)
    have hr2 : (strandRadius (-d.a) z)^2 = (z 0+d.a)^2+(z 1)^2+(z 2)^2 := by
      simpa only [strandRadius, sub_neg_eq_add] using
        Real.sq_sqrt (show 0 ≤ (z 0+d.a)^2+(z 1)^2+(z 2)^2 by positivity)
    rw [mul_pow, hr1, hr2]
    exact mul_le_mul (by nlinarith) (by nlinarith) hb (by positivity)

theorem scalar_local_laplacian
    (d : Data) (hs : KWMinimumTarget.ScalarData d) (M : ℝ)
    (hM : WeightBound d.a M (weight d))
    (c : SpatialPoint) (hc : c ∈ spatialH) :
    ∀ z ∈ coordinateBall c (c 2 / 2),
      |coordinateLaplacian (scalarOnSlice d) z| ≤ 4 * Real.exp (2*M) / (c 2)^2 := by
  intro z hz
  have hh := ball_height c z hc hz
  have hc0 : 0 < c 2 := hc
  have hz0 : 0 < z 2 := by linarith
  have hzH : z ∈ spatialH := hz0
  have hS := hs.2.1 (z 0,z 1,z 2) hz0
  have ht : coordinateLaplacian (scalarOnSlice d) z =
      KWCoordinateLaplacian.laplacian d.scalar (z 0,z 1,z 2) :=
    coordinate_transport d.scalar z
  have hu : scalarOnSlice d z = d.scalar (z 0,z 1,z 2) := rfl
  have hpot := potential_bound d z
  have hsign : coordinateLaplacian (scalarOnSlice d) z =
      -(KWPolynomialKWReconstruction.potential (roots d) (z 0,z 1,z 2) *
        Real.exp (-2*scalarOnSlice d z)) := by
    rw [ht, hu]
    unfold KWCoordinateLaplacian.scalarResidual at hS
    linarith
  rw [hsign, abs_neg, abs_of_nonneg (mul_nonneg hpot.1 (Real.exp_pos _).le)]
  have hl := (hM.2.2 z hzH).1
  change Real.exp (-M)*z 2*strandRadius d.a z*strandRadius (-d.a) z ≤
    Real.exp (scalarOnSlice d z) at hl
  have hb := KerRealLaplacianAlgebra912.weighted_potential_bound
    (KWPolynomialKWReconstruction.potential (roots d) (z 0,z 1,z 2))
    (scalarOnSlice d z) M (z 2) (strandRadius d.a z*strandRadius (-d.a) z)
    hz0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    hpot.2 (by simpa only [mul_assoc] using hl)
  exact hb.trans (KerRealLaplacianAlgebra912.height_rescale
    (Real.exp (2*M)) (z 2) (c 2) (Real.exp_pos _).le hc0 hh)
end KerRealScalarLocalLaplacian912
