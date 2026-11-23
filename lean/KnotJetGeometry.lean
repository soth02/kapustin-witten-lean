import KnotNormalizationCoefficient

set_option autoImplicit false
noncomputable section
namespace KWKnotJetGeometry
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWKnotValue
open KWKnotNormalization KWA3ScalarRescaleDefs
open KWA3ScalarForcingHolder (scalarBall)

theorem height_le_distance (d : Data) (j : Fin 2) (p : Point) (hy : 0<p 3) :
    p 3≤distance d j p := by
  have hr : 0≤distance d j p := Real.sqrt_nonneg _
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)]

theorem small_radius_region (d : Data) (ha : 0<d.a) (j : Fin 2) (p : Point)
    (hy : 0<p 3) (hr : distance d j p<d.a/4) :
    vectorPoint p∈spatialRegion d j := by
  refine ⟨hy,?_⟩
  have hn : 0≤distance d j p := Real.sqrt_nonneg _
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  change 0<(p 1-center d (Fin.rev j))^2+(p 2)^2
  by_contra h
  have hz : (p 1-center d (Fin.rev j))^2=0 := by nlinarith [sq_nonneg (p 1-center d (Fin.rev j)),sq_nonneg (p 2)]
  have he := sq_eq_zero_iff.mp hz
  have hp : p 1=center d (Fin.rev j) := sub_eq_zero.mp he
  rw [hp] at hs
  have hsq : (distance d j p)^2<(d.a/4)^2 :=
    by nlinarith [mul_pos (sub_pos.mpr hr) (show 0<d.a/4+distance d j p by linarith)]
  have hcenters : (center d (Fin.rev j)-center d j)^2=4*d.a^2 := by
    fin_cases j <;> norm_num [KWTargetApproximation.center,Fin.rev] <;> ring
  rw [hcenters] at hs
  nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]

theorem normalized_cube_region (d : Data) (ha : 0<d.a) (j : Fin 2)
    (r0 : ℝ) (_hr0 : 0<r0) (hra : r0<d.a/4) (p : Point)
    (hy : 0<p 3) (hp : distance d j p<r0/2) (z : Spatial) (hz : z∈scalarBall) :
    vectorPoint p+p 3 •z∈spatialRegion d j ∧
      distance d j (transversePoint p (p 3) z)<r0 ∧
      0<(transversePoint p (p 3) z) 3 ∧
      (transversePoint p (p 3) z) 3≤2*p 3 := by
  have hd := (KWScalarNormalizedGeometry.distance_comparison d p z hz j).2
  have hnew : distance d j (transversePoint p (p 3) z)<r0 := by linarith
  have hh := KWA3ScalarHeightBalls.transverse_height_bounds p hy z hz
  have hreg := small_radius_region d ha j (transversePoint p (p 3) z) hh.1 (hnew.trans hra)
  have he : vectorPoint (transversePoint p (p 3) z)=vectorPoint p+p 3 •z := by
    ext i
    fin_cases i <;> rfl
  rw [he] at hreg
  exact ⟨hreg,hnew,hh.1,by linarith [hh.2.2]⟩

end KWKnotJetGeometry
