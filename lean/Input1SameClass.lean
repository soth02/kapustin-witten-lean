import Input1ConePackage062
import Consumer214
import Input1AngularBounds034

set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
open scoped ContDiff
namespace Input1SameClass

/-- The actual homogeneous field in the T6P conclusion, in its prescribed frame. -/
noncomputable def cone (lambda : ℝ) (H : E → V) (x : Space) : V :=
  ‖x‖ ^ (-lambda) • frame (-1) (‖x‖⁻¹ • x)
    (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1]))

/-- On a unit direction the forward frame reads the disk value back from this field. -/
theorem trace (lambda : ℝ) (H : E → V) (p : Sphere) :
    U p (cone lambda H p.val) = H (diskCoordinates p) := by
  have hun : ‖p.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  simpa only [cone, hun, Real.one_rpow, inv_one, one_smul, Uinv, diskCoordinates]
    using U_Uinv p (H (diskCoordinates p))

/-- The original completed element is zero when its own T6P field vanishes on the cone. -/
theorem recover (lambda : ℝ) (zeta : SourceHS735) (f0 : Sphere → V)
    (hf : MemLp f0 2 area) (hclass : hf.toLp f0 = sourceInclusion735 zeta)
    (H : E → V) (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hvan : ∀ x : Space, 0 < x 2 → cone lambda H x = 0) : zeta = 0 := by
  have hupper : ∀ᵐ p ∂area, p ∈ upper :=
    ae_restrict_mem upper_open.measurableSet
  have hfzero : f0 =ᵐ[area] 0 := by
    filter_upwards [hae, hupper] with p hp hpu
    rw [hp, ← trace lambda H p, hvan p.val hpu]
    exact frame_zero 1 p.val
  have hz : sourceInclusion735 zeta = 0 := by
    rw [← hclass]
    exact Lp.ext ((hf.coeFn_toLp.trans hfzero).trans (Lp.coeFn_zero V 2 area).symm)
  exact KerRealSourceInclusionInjective214Consumer.consumerDischarged214
    Input1AngularBounds034.angular_bounds
    (hz.trans (KerRealSourceInclusionInjective214.sourceInclusion735_zero214
      Input1AngularBounds034.angular_bounds).symm)

end Input1SameClass
#print axioms Input1SameClass.trace
#print axioms Input1SameClass.recover

