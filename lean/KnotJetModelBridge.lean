import KnotJetOtherFactor
import KnotJetGeometry

set_option autoImplicit false
noncomputable section
namespace KWKnotJetModelBridge
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWKnotNormalization KWKnotValue KWKnotJetOtherFactor KWA3ScalarRescaleDefs
open KWStaticKWReconstruction (gradient)
open KWA3ScalarFirstJetLipschitz (spatialDeriv_eq_fderiv)
open Set Filter
open scoped ContDiff Topology

def spatialU (d : Data) (z : Spatial) : ℝ := d.scalar (tuplePoint z)
def spatialModel (d : Data) (j : Fin 2) (z : Spatial) : ℝ :=
  knotScalar d j (KWKnotValue.spatialPoint (tuplePoint z))

theorem spatial_model_smooth (d : Data) (j : Fin 2) (ha : 0<d.a)
    (z : Spatial) (hy : 0<z 2) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (spatialModel d j) z := by
  have hR : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun w : Spatial=>(w 0-center d j)^2+(w 1)^2+(w 2)^2) z :=
    (((((contDiff_apply ℝ ℝ (0 : Fin 3)).sub contDiff_const).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).add
      ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2)).contDiffAt
  have hpos : 0<(z 0-center d j)^2+(z 1)^2+(z 2)^2 := by
    nlinarith [sq_nonneg (z 0-center d j),sq_nonneg (z 1),sq_pos_of_pos hy]
  have hc : 0 < |2*center d j| := abs_pos.mpr (mul_ne_zero (by norm_num) (center_nonzero d j ha))
  exact ((contDiffAt_const.mul (contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt).mul
    (hR.sqrt hpos.ne')).log (ne_of_gt (mul_pos (mul_pos hc hy) (Real.sqrt_pos.mpr hpos)))

theorem spatial_split (d : Data) (j : Fin 2) (ha : 0<d.a)
    (z : Spatial) (hy : 0<z 2) :
    spatialU d z-spatialModel d j z=
      spatialReduced d j z+(otherLog d j z-Real.log (|2*center d j|)) := by
  have hR : 0<Real.sqrt ((z 0-center d j)^2+(z 1)^2+(z 2)^2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (z 0-center d j),sq_nonneg (z 1),sq_pos_of_pos hy])
  have hc : |2*center d j|≠0 := abs_ne_zero.mpr (mul_ne_zero (by norm_num) (center_nonzero d j ha))
  change d.scalar (tuplePoint z)-Real.log (|2*center d j| *z 2*Real.sqrt _) =
    (d.scalar (tuplePoint z)-(Real.log (Real.sqrt ((z 0-center d (Fin.rev j))^2+(z 1)^2))+
      Real.log (z 2*Real.sqrt _)))+(Real.log (Real.sqrt ((z 0-center d (Fin.rev j))^2+(z 1)^2))-_)
  dsimp [KWKnotValue.spatialPoint,tuplePoint]
  rw [mul_assoc,Real.log_mul hc (ne_of_gt (mul_pos hy hR))]
  ring

theorem physical_split (d : Data) (j : Fin 2) (ha : 0<d.a) (p : Point) (hy : 0<p 3) :
    U d p-knotScalar d j p=reducedRemainder d j p+
      (otherLog d j (vectorPoint p)-Real.log (|2*center d j|)) :=
  spatial_split d j ha (vectorPoint p) hy

theorem target_gradient_bridge (d : Data) (j : Fin 2) (p : Point) (i : Fin 3) :
    spatialDeriv (spatialU d) (vectorPoint p) i=gradient (U d) i p ∧
    spatialDeriv (spatialModel d j) (vectorPoint p) i=gradient (knotScalar d j) i p := by
  constructor <;> fin_cases i <;>
    simp [spatialDeriv,spatialU,spatialModel,tuplePoint,vectorPoint,gradient,
      KWStaticKWDerivatives.coordDeriv,KWStaticKWDerivatives.slice,U,
      KWScalarCoordinateBridge.liftSpatial,KWScalarCoordinateBridge.spatialPoint,
      KWKnotValue.spatialPoint,knotScalar,distance] <;> rfl

theorem physical_gradient_split (d : Data) (j : Fin 2) (ha : 0<d.a) (hs : ScalarSmooth d)
    (p : Point) (hp : vectorPoint p∈spatialRegion d j) (i : Fin 3) :
    gradient (U d) i p-gradient (knotScalar d j) i p=
      gradient (reducedRemainder d j) i p+spatialDeriv (otherLog d j) (vectorPoint p) i := by
  let z := vectorPoint p
  have hu : DifferentiableAt ℝ (spatialU d) z :=
    ((hs.contDiffAt ((isOpen_lt continuous_const continuous_snd.snd : IsOpen scalarHalfSpace).mem_nhds hp.1)).comp z
      tuple_smooth.contDiffAt).differentiableAt (by simp)
  have hk := (spatial_model_smooth d j ha z hp.1).differentiableAt (by simp)
  have hh := ((spatial_smooth d j hs).contDiffAt ((spatial_region_open d j).mem_nhds hp)).differentiableAt (by simp)
  have ho := ((other_smooth d j).contDiffAt ((other_region_open d j).mem_nhds
    (show z∈otherRegion d j from hp.2))).differentiableAt (by simp)
  have he : (fun w=>spatialU d w-spatialModel d j w)=ᶠ[𝓝 z]
      (fun w=>spatialReduced d j w+(otherLog d j w-Real.log (|2*center d j|))) := by
    filter_upwards [(spatial_region_open d j).mem_nhds hp] with w hw
    exact spatial_split d j ha w hw.1
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_sub hu hk,fderiv_add hh (ho.sub_const _),
    fderiv_sub ho (differentiableAt_const _),fderiv_const] at he'
  simp only [Pi.zero_apply,sub_zero] at he'
  rw [←(target_gradient_bridge d j p i).1,←(target_gradient_bridge d j p i).2,
    ←spatial_gradient_physical d j p i,
    spatialDeriv_eq_fderiv hu i,spatialDeriv_eq_fderiv hk i,
    spatialDeriv_eq_fderiv hh i,spatialDeriv_eq_fderiv ho i]
  exact congrArg (fun L : Spatial→L[ℝ] ℝ=>L (Pi.single i 1)) he'

end KWKnotJetModelBridge
