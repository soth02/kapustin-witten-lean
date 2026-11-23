import Input1LocalLiftMass
import Input1ConeHReg
import Input1SmoothConeComplete
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Input1UpperGraphGeometry1547 Input1ConeWeakLift
open scoped ContDiff
namespace Input1FirstOrderRecovery

/-- The original 3D regularity theorem supplies a smooth disk representative
of this very angular function when its homogeneous lift is a weak solution. -/
theorem disk_of_weak_lift (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (lambda : ℝ) (f : Sphere → V) (hm : Measurable f) (hf : MemLp f 2 area)
    (hw : Input1ConeHReg.NativeWeak (lift lambda f)) :
    ∃ H : E → V, ContDiffOn ℝ ∞ H B ∧ ∀ᵐ p ∂area, f p = H (diskCoordinates p) := by
  obtain ⟨G,hg,hae⟩ := Input1ConeHReg.nativeApply hReg (lift lambda f)
    (Input1LocalLiftMass.local_memLp lambda f hm hf) hw
  exact Input1GoodRadius.disk_representative lambda f (lift lambda f) G
    (fun r hr p => lift_ray lambda f p r hr) hg hae

/-- Uses the original first-order angular testing, actual completed class,
and the existing closed-interval smooth-cone proof. -/
theorem eigenvector_zero (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (lambda : ℝ) (hl : (1/2:ℝ) ≤ lambda) (hu : lambda ≤ (3/2:ℝ))
    (z : SourceHS735) (he : sourceOmega735 z = lambda • sourceInclusion735 z)
    (f : Sphere → V) (hm : Measurable f) (hf : MemLp f 2 area)
    (hc : hf.toLp f = sourceInclusion735 z) (hOmega : Input1IntegralWeak1540.WeakOmega f lambda)
    (hw : Input1ConeHReg.NativeWeak (lift lambda f)) : z = 0 := by
  obtain ⟨H,hH,hae⟩ := disk_of_weak_lift hReg lambda f hm hf hw
  apply Input1SameClass.recover lambda z f hf hc H hae
  exact Input1SmoothConeComplete.smooth_cone_vanishing lambda hl hu z he f hf hc H hH hae
    (Input1ConeFieldSmooth061.cone_field_smooth lambda H hH)
    (Input1ConeEquation061.cone_equation f lambda hOmega H hH hae)

end Input1FirstOrderRecovery
#print axioms Input1FirstOrderRecovery.disk_of_weak_lift
#print axioms Input1FirstOrderRecovery.eigenvector_zero
