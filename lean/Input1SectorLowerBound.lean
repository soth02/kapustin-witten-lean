import Input1SectorCone
import Input1StepALowerBound
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1SameClass
open Input1StepBSectors Input1ReviewedLowerBound
open scoped ContDiff
namespace Input1SectorLowerBound

/-- All predicates here are evaluated on the original eigenvector's own cone field. -/
def OnEigenCone (Q : V → Prop) : Prop :=
  ∀ (lambda : ℝ), (1/2 : ℝ) ≤ lambda → lambda ≤ (3/2 : ℝ) →
    ∀ z : SourceHS735, sourceOmega735 z = lambda • sourceInclusion735 z →
    ∀ (f0 : Sphere → V) (hf : MemLp f0 2 area), hf.toLp f0 = sourceInclusion735 z →
    ∀ H : E → V, ContDiffOn ℝ ∞ H B → (∀ᵐ p ∂area, f0 p = H (diskCoordinates p)) →
      ContDiffOn ℝ ∞ (cone lambda H) {x : Space | 0 < x 2} →
      (∀ q : Space, 0 < q 2 → Xi2 (cone lambda H) q = 0) →
      ∀ q : Space, 0 < q 2 → Q (cone lambda H q)

theorem smoothConeVanishing (h1 : OnEigenCone (fun v => sector1 v = 0))
    (h2 : OnEigenCone (fun v => sector2 v = 0)) (h3 : OnEigenCone (fun v => sector3 v = 0)) :
    SmoothConeVanishing := by
  intro lambda hl hu z hEig f0 hf hclass H hH hae hs hXi q hq
  exact Input1SectorCone.cone_zero_of_three lambda hl hu z f0 hf hclass H hae hs hXi q hq
    (h1 lambda hl hu z hEig f0 hf hclass H hH hae hs hXi q hq)
    (h2 lambda hl hu z hEig f0 hf hclass H hH hae hs hXi q hq)
    (h3 lambda hl hu z hEig f0 hf hclass H hH hae hs hXi q hq)

theorem core_lower_bound (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (hER : DiskEllipticRegularity) (hCP2 : AngularSquareInDiskCoordinates)
    (h1 : OnEigenCone (fun v => sector1 v = 0))
    (h2 : OnEigenCone (fun v => sector2 v = 0)) (h3 : OnEigenCone (fun v => sector3 v = 0))
    (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1ReviewedLowerBound.core_lower_bound hReg hER hCP2 (smoothConeVanishing h1 h2 h3) d

end Input1SectorLowerBound
#print axioms Input1SectorLowerBound.core_lower_bound
