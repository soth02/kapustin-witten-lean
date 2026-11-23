import Input1Case1Exclusion
import Input1Case1ConeData
import Input1Case1Local
import Input1Case1ModelDivergence
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1StepBSectors
open Input1Case1Source Input1Case1ConeData
open scoped ContDiff
namespace Input1Case1Vanishing

/-- The first sector of the original field vanishes at every point above the equator.
The original source class provides the Hardy control. The only differential assumption
is the cone equation already supplied by its disk representative. -/
theorem case1 (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (z : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 z) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0)
    (q : Space) (hq : 0 < q 2) : sector1 (Input1SameClass.cone lambda H q) = 0 := by
  let psi := Input1SameClass.cone lambda H
  let u (x : Space) := (sector1 (psi x)).1
  let v (x : Space) := (sector1 (psi x)).2
  have cs : ContinuousOn (fun p : Sphere => psi p.val) upper :=
    hs.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
  have cU : ContinuousOn (fun p : Sphere => u p.val) upper := by
    simp only [u, ← left_eq]
    exact (coeff 0 1).continuous.comp_continuousOn cs
  have cV : ContinuousOn (fun p : Sphere => v p.val) upper := by
    simp only [v, ← right_eq]
    exact (coeff 6 3).continuous.comp_continuousOn cs
  have hd (x : Space) (hx : 0 < x 2) : DifferentiableAt ℝ psi x :=
    (hs.contDiffAt ((isOpen_lt continuous_const
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hx)).differentiableAt (by simp)
  have hcompact := Input1Case1ModelDivergence.compact_test_of_model_div lambda u v (field_smooth psi hs)
    (fun c hc x _ => field_scaling lambda H c hc x)
    (fun x hx => Input1Case1Local.div_current_of_Xi2 psi x (hd x hx) (hXi x hx))
  have hupper := Input1Case1Exclusion.exclude lambda hl hu _ _ cU cV (hardy lambda z f0 hf hclass H hae hs) hcompact
  apply sector_of_trace lambda H _ q hq
  intro p hp
  exact Prod.ext (hupper p hp).1 (hupper p hp).2

end Input1Case1Vanishing
#print axioms Input1Case1Vanishing.case1
