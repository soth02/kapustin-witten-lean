import KnotEquation
import ScalarAffineJets
import ScalarNormalizedGeometry

/-! Canonical height rescaling of the literal reduced knot scalar. Spatial
indices0,1,2 correspond exactly to physical indices1,2,3. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotNormalization
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWKnotValue
open KWA3ScalarRescaleDefs KWScalarAffineJets
open KWStaticKWReconstruction (gradient)
open Set Filter
open scoped Topology ContDiff

def tuplePoint (z : Spatial) : KWCoordinateLaplacian.Point := (z 0,z 1,z 2)
def vectorPoint (p : Point) : Spatial := ![p 1,p 2,p 3]
def spatialReduced (d : Data) (j : Fin 2) (z : Spatial) : ℝ :=
  reducedSpatial d j (tuplePoint z)
def normalized (d : Data) (j : Fin 2) (p : Point) (z : Spatial) : ℝ :=
  spatialReduced d j (vectorPoint p+(p 3) •z)
def spatialRegion (d : Data) (j : Fin 2) : Set Spatial :=
  tuplePoint ⁻¹' KWKnotEquation.region d j

theorem tuple_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) tuplePoint :=
  (contDiff_apply ℝ ℝ 0).prodMk ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))

theorem spatial_region_open (d : Data) (j : Fin 2) : IsOpen (spatialRegion d j) :=
  (KWKnotEquation.region_open d j).preimage tuple_smooth.continuous

theorem spatial_smooth (d : Data) (j : Fin 2) (hs : ScalarSmooth d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (spatialReduced d j) (spatialRegion d j) := by
  intro z hz
  exact ((KWKnotEquation.reduced_smooth d j hs _ hz).comp z tuple_smooth.contDiffAt).contDiffWithinAt

theorem tuple_laplacian (f : KWCoordinateLaplacian.Point→ℝ) (z : Spatial) :
    laplacian (fun w=>f (tuplePoint w)) z=KWCoordinateLaplacian.laplacian f (tuplePoint z) := by
  simp [laplacian,hessian,spatialDeriv,tuplePoint,KWCoordinateLaplacian.laplacian,
    KWCoordinateLaplacian.xSlice,KWCoordinateLaplacian.wSlice,KWCoordinateLaplacian.ySlice]
  rfl

theorem normalized_literal (d : Data) (j : Fin 2) (p : Point) (z : Spatial) :
    normalized d j p z=reducedRemainder d j (transversePoint p (p 3) z) := rfl

theorem normalized_smooth (d : Data) (j : Fin 2) (hs : ScalarSmooth d) (p : Point)
    (Ω : Set Spatial) (hΩ : ∀z∈Ω,vectorPoint p+(p 3) •z∈spatialRegion d j) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (normalized d j p) Ω :=
  (spatial_smooth d j hs).comp (affine_smooth (vectorPoint p) (p 3)).contDiffOn hΩ

theorem spatial_gradient_physical (d : Data) (j : Fin 2) (p : Point) (i : Fin 3) :
    spatialDeriv (spatialReduced d j) (vectorPoint p) i=
      gradient (reducedRemainder d j) i p := by
  fin_cases i <;>
    simp [spatialDeriv,spatialReduced,reducedSpatial,tuplePoint,vectorPoint,gradient,
      KWStaticKWDerivatives.coordDeriv,KWStaticKWDerivatives.slice,reducedRemainder,
      KWKnotValue.spatialPoint,U,KWScalarCoordinateBridge.liftSpatial,
      KWScalarCoordinateBridge.spatialPoint,transversePoint,distance,
      KWTargetOrdinaryBound.planarDistance,boundaryPoint] <;> rfl

theorem normalized_gradient_center (d : Data) (j : Fin 2) (hs : ScalarSmooth d)
    (p : Point) (hp : vectorPoint p∈spatialRegion d j) (i : Fin 3) :
    spatialDeriv (normalized d j p) 0 i=p 3*gradient (reducedRemainder d j) i p := by
  have hd := (spatial_smooth d j hs).contDiffAt ((spatial_region_open d j).mem_nhds hp)
  change spatialDeriv (fun z=>spatialReduced d j (vectorPoint p+p 3 •z)) 0 i=_
  rw [affine_partial _ _ _ _ (by simpa using hd.differentiableAt (by simp)) i]
  simp only [smul_zero,add_zero,spatial_gradient_physical]

theorem normalized_equation (d : Data) (j : Fin 2) (hs : ScalarSmooth d) (hS1 : S1 d)
    (p : Point) (z : Spatial) (hp : vectorPoint p+(p 3) •z∈spatialRegion d j)
    (hy : p 3≠0) :
    laplacian (normalized d j p) z=
      (((1+z 2)^2)⁻¹-(p 3)^2/
        KWKnotEquation.fullSquare (center d j) (tuplePoint (vectorPoint p+(p 3) •z)))*
      (1-Real.exp (-2*normalized d j p z)) := by
  change laplacian (fun w=>spatialReduced d j (vectorPoint p+p 3 •w)) z=_
  rw [affine_laplacian (spatialRegion d j) (spatial_region_open d j)
    (spatialReduced d j) (spatial_smooth d j hs) (vectorPoint p) (p 3) z hp]
  rw [show laplacian (spatialReduced d j) (vectorPoint p+p 3 •z)=_ from
    tuple_laplacian (reducedSpatial d j) (vectorPoint p+p 3 •z)]
  rw [(KWKnotEquation.reduced_equation d j hs hS1 _ hp.1 hp.2).2]
  have hh : (tuplePoint (vectorPoint p+p 3 •z)).2.2=p 3*(1+z 2) := by
    simp [tuplePoint,vectorPoint]
    ring
  rw [hh,mul_pow]
  have hnz : 1+z 2≠0 := by
    have hhpos := hp.1
    rw [hh] at hhpos
    exact (mul_ne_zero_iff.mp (ne_of_gt hhpos)).2
  change (p 3)^2*((1/((p 3)^2*(1+z 2)^2)-1/_)*(1-Real.exp _))=_
  dsimp only [normalized,spatialReduced]
  field_simp [hy,hnz]
  ring

end KWKnotNormalization
