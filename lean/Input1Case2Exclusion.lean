import Input1Case2Data
import Input1Case2Sector
import Input1PuncturedVanishing
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Input1StepAProjection Input1StepBSectors Input1Case2Embedding Input1Case2Quotient Input1UpperGraphGeometry1547
open scoped ContDiff Topology
namespace Input1Case2Exclusion

/-- The neutral b and β coordinates and the positive-weight o coordinate of the
original cone vanish at all positive heights, including the axis. -/
theorem case2 (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (zeta : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 zeta) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0) :
    ∀ x : Space, 0 < x 2 → sector2 (Input1SameClass.cone lambda H x) = 0 := by
  let psi := Input1SameClass.cone lambda H
  have hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0 := fun x hx => (P27_eq_zero_iff _).mpr
    (Input1StepAVanishing.stepA lambda hl hu zeta f0 hf hclass H hae hs hXi x hx)
  apply Input1Case2Sector.recover psi hs hXi hP
  apply Input1PuncturedVanishing.vanish lambda hl hu (G psi) (smooth psi hs)
    (fun c hc x _ => Input1Case2Sector.hom lambda H c hc x) (equation psi hs hXi hP)
    (Input1Case2Trace.measurable psi hs)
  · simp only [G,norm_embed]
    exact collar_hardy lambda H f0 hf hae hs
  · exact Input1Case2Data.pole lambda hl hu zeta f0 hf hclass H hae hs hXi

end Input1Case2Exclusion
#print axioms Input1Case2Exclusion.case2
