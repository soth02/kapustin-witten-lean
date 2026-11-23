import A3ScalarRescaleDefs
import OrdinaryScalarEquation
noncomputable section
namespace KWA3ScalarRemainderEquation
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWActualRemainderJets KWTargetScalarResidualInput KWTargetOrdinaryTrace
open KWStaticKWDerivatives (coordDeriv slice timeSpatial)
open KWScalarCoordinateBridge
open Set Filter
open scoped Topology ContDiff

def ordinaryRegion (d : Data) : Set Point :=
  {p | p∈halfSpace ∧ boundaryPoint p∈ordinaryBoundary d}

theorem ordinaryRegion_open (d : Data) : IsOpen (ordinaryRegion d) := by
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (continuous_apply 3)
  · apply isOpen_lt continuous_const
    have he : (fun p : Point=>boundaryModulus d (boundaryPoint p)) =
        (fun p : Point=>Real.sqrt (((p 1)^2-(p 2)^2-d.a^2)^2+(2*p 1*p 2)^2)) := by
      funext p
      unfold boundaryModulus
      congr 1
      simp [Pr,Pi,roots,polyRe,polyIm,KWComplexRootPotential.polynomial,
        KWComplexRootPotential.factor,boundaryPoint,extendPoint]
      ring
    rw [he]
    fun_prop

theorem ordinary_collar (d : Data) (p : Point) (hp : p∈ordinaryRegion d) :
    spatialPoint p∈KWTargetOrdinaryScalar.collar d.a := by
  have ho := hp.2
  change 0<Real.sqrt _ at ho
  rw [Real.sqrt_pos] at ho
  have hid : ((p 1-d.a)^2+(p 2)^2)*((p 1+d.a)^2+(p 2)^2)=
      (Pr d (extendPoint (boundaryPoint p) 0))^2+
      (Pi d (extendPoint (boundaryPoint p) 0))^2 := by
    simp [Pr,Pi,roots,polyRe,polyIm,KWComplexRootPotential.polynomial,
      KWComplexRootPotential.factor,extendPoint,boundaryPoint]
    ring
  have hm : 0<((p 1-d.a)^2+(p 2)^2)*((p 1+d.a)^2+(p 2)^2) := by
    rw [hid]; exact ho
  have h1 : 0<(p 1-d.a)^2+(p 2)^2 := by
    nlinarith [sq_nonneg (p 1-d.a),sq_nonneg (p 2)]
  have h2 : 0<(p 1+d.a)^2+(p 2)^2 := by
    nlinarith [sq_nonneg (p 1+d.a),sq_nonneg (p 2)]
  exact ⟨hp.1,h1,by simpa [KWTargetOrdinaryScalar.planarSquare,spatialPoint] using h2⟩

theorem scalar_remainder_lift (d : Data) (p : Point) (hp : p∈ordinaryRegion d) :
    scalarRemainder d p=liftSpatial (KWTargetOrdinaryScalar.remainder d) p := by
  have he := KWTargetOrdinaryScalar.reference_eq_target_log d (spatialPoint p)
    (ordinary_collar d p hp)
  have hm : boundaryModulus d ![0,p 1,p 2]=boundaryModulus d (boundaryPoint p) := rfl
  simp only [spatialPoint] at he
  rw [hm,Real.log_mul (ne_of_gt hp.1) (ne_of_gt hp.2)] at he
  unfold scalarRemainder liftSpatial KWTargetOrdinaryScalar.remainder
  change U d p - _ = d.scalar (spatialPoint p) - _
  rw [show KWTargetOrdinaryScalar.reference d.a (spatialPoint p)=_ from he]
  rfl

theorem coordDeriv_congr_nhds {f g : Point→ℝ} {p : Point}
    (he : f=ᶠ[𝓝 p] g) (i : Fin 4) : coordDeriv f p i=coordDeriv g p i := by
  have ht : Tendsto (fun t=>Function.update p i t) (𝓝 (p i)) (𝓝 p) := by
    simpa using (hasDerivAt_update p i (p i)).continuousAt.tendsto
  exact (he.comp_tendsto ht).deriv_eq

theorem scalar_gradient_eq (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈ordinaryRegion d) (i : Fin 3) :
    coordDeriv (scalarRemainder d) p i.succ=gradientError d p i := by
  have he := (scalar_remainder_jets d hs p hp.1 hp.2 i.succ).deriv
  simpa [timeSpatial] using he

theorem hessian_trace_equation (d : Data) (hs : ScalarSmooth d) (hS1 : S1 d)
    (p : Point) (hp : p∈ordinaryRegion d) :
    hessianError d p 0 0+hessianError d p 1 1+hessianError d p 2 2=
      (1-Real.exp (-2*scalarRemainder d p))/(p 3)^2 := by
  have hn := (ordinaryRegion_open d).mem_nhds hp
  have hg (i : Fin 3) : (fun q=>gradientError d q i)=ᶠ[𝓝 p]
      (fun q=>coordDeriv (liftSpatial (KWTargetOrdinaryScalar.remainder d)) q i.succ) := by
    filter_upwards [hn] with q hq
    rw [←scalar_gradient_eq d hs q hq i]
    apply coordDeriv_congr_nhds
    filter_upwards [(ordinaryRegion_open d).mem_nhds hq] with r hr
    exact scalar_remainder_lift d r hr
  have hh (i : Fin 3) := coordDeriv_congr_nhds (hg i) i.succ
  have he := (KWTargetOrdinaryScalar.remainder_equation d hs hS1
    (spatialPoint p) (ordinary_collar d p hp)).2
  rw [KWScalarResponse.response_mul] at he
  unfold hessianError
  rw [hh 0,hh 1,hh 2]
  change KWStaticKWReconstruction.laplacian (liftSpatial (KWTargetOrdinaryScalar.remainder d)) p = _
  rw [show KWStaticKWReconstruction.laplacian (liftSpatial (KWTargetOrdinaryScalar.remainder d)) p = _ from spatial_laplacian _ p,he]
  rw [scalar_remainder_lift d p hp]
  rfl

end KWA3ScalarRemainderEquation
