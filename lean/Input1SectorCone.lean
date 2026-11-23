import Input1Case4Join064
import Input1Case4RecoverCone064
import Input1StepBSectors
import Input1StepAVanishing
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
open Input1StepAProjection Input1StepBSectors
open scoped ContDiff
namespace Input1SectorCone

/-- Step A and the Case-4 pairing evaluated on the same original framed cone,
including positive-height points on the axis. -/
theorem projected_and_fourth (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (z : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 z) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0)
    (q : Space) (hq : 0 < q 2) :
    P27 (Input1SameClass.cone lambda H q) = 0 ∧ sector4 (Input1SameClass.cone lambda H q) = 0 := by
  let psi := Input1SameClass.cone lambda H
  have rows := Input1StepAVanishing.stepA lambda hl hu z f0 hf hclass H hae hs hXi
  have hb (x : Space) (hx : 0 < x 2) : DifferentiableAt ℝ psi x :=
    (hs.contDiffAt ((isOpen_lt continuous_const
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hx)).differentiableAt (by simp)
  have pairing := Input1Case4Join064.case4_pairing_zero lambda (by linarith) psi hb hXi
    (fun x hx j => ⟨(rows x hx).1 j, (rows x hx).2 j⟩)
    (fun c hc x _ => Input1StepAConeRows.cone_scaling lambda H c hc x)
  exact ⟨(P27_eq_zero_iff _).mpr (rows q hq), (sector4_eq_zero_iff _).mpr
    (Input1Case4RecoverCone064.w_eq_on_cone psi hs.continuousOn pairing q hq)⟩

/-- Cases 1, 2 and 3 at this point suffice to recover all 24 real components. -/
theorem cone_zero_of_three (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (z : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 z) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0)
    (q : Space) (hq : 0 < q 2)
    (h1 : sector1 (Input1SameClass.cone lambda H q) = 0)
    (h2 : sector2 (Input1SameClass.cone lambda H q) = 0)
    (h3 : sector3 (Input1SameClass.cone lambda H q) = 0) :
    Input1SameClass.cone lambda H q = 0 := by
  obtain ⟨hP,h4⟩ := projected_and_fourth lambda hl hu z f0 hf hclass H hae hs hXi q hq
  exact eq_zero_of_sectors _ hP h1 h2 h3 h4

end Input1SectorCone
#print axioms Input1SectorCone.projected_and_fourth
#print axioms Input1SectorCone.cone_zero_of_three
