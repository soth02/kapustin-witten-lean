import Input1StepAVanishing
import Input1ReviewedLowerBound
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1SameClass
open Input1ReviewedLowerBound
open scoped BigOperators ContDiff
namespace Input1StepALowerBound

/-- The six remaining rows, with the two Step A conclusions available to subsequent steps. -/
def RemainingRowsVanishing : Prop :=
  ∀ (lambda : ℝ), (1 / 2 : ℝ) ≤ lambda → lambda ≤ (3 / 2 : ℝ) →
    ∀ z : SourceHS735, sourceOmega735 z = lambda • sourceInclusion735 z →
    ∀ (f0 : Sphere → V) (hf : MemLp f0 2 area), hf.toLp f0 = sourceInclusion735 z →
    ∀ H : E → V, ContDiffOn ℝ ∞ H B → (∀ᵐ p ∂area, f0 p = H (diskCoordinates p)) →
      ContDiffOn ℝ ∞ (cone lambda H) {x : Space | 0 < x 2} →
      (∀ q : Space, 0 < q 2 → Xi2 (cone lambda H) q = 0) →
      (∀ q : Space, 0 < q 2 →
        (∀ j : Fin 3, cone lambda H q (2,j) = 0) ∧ (∀ j : Fin 3, cone lambda H q (7,j) = 0)) →
      ∀ q : Space, 0 < q 2 → ∀ r : Fin 8, r ≠ 2 → r ≠ 7 →
        ∀ j : Fin 3, cone lambda H q (r,j) = 0

theorem smoothConeVanishing_of_remaining (hrem : RemainingRowsVanishing) : SmoothConeVanishing := by
  intro lambda hl hu z hEig f0 hf hclass H hH hae hs hXi
  have rows := Input1StepAVanishing.stepA lambda hl hu z f0 hf hclass H hae hs hXi
  have rest := hrem lambda hl hu z hEig f0 hf hclass H hH hae hs hXi rows
  intro q hq
  ext ⟨r,j⟩
  change cone lambda H q (r,j) = 0
  by_cases h2 : r = 2
  · subst r
    exact (rows q hq).1 j
  by_cases h7 : r = 7
  · subst r
    exact (rows q hq).2 j
  exact rest q hq r h2 h7 j

/-- The same disk witness of the original completed eigenvector satisfies Step A. -/
theorem stepA_of_eigenvector (hER : DiskEllipticRegularity) (hCP2 : AngularSquareInDiskCoordinates)
    (lambda : ℝ) (hl : (1 / 2 : ℝ) ≤ lambda) (hu : lambda ≤ (3 / 2 : ℝ))
    (z : SourceHS735) (hEig : sourceOmega735 z = lambda • sourceInclusion735 z) :
    ∃ (f0 : Sphere → V) (hf : MemLp f0 2 area), hf.toLp f0 = sourceInclusion735 z ∧
      ∃ H : E → V, ContDiffOn ℝ ∞ H B ∧ (∀ᵐ p ∂area, f0 p = H (diskCoordinates p)) ∧
        ContDiffOn ℝ ∞ (cone lambda H) {x : Space | 0 < x 2} ∧
        (∀ q : Space, 0 < q 2 → Xi2 (cone lambda H) q = 0) ∧
        ∀ q : Space, 0 < q 2 →
          (∀ j : Fin 3, cone lambda H q (2,j) = 0) ∧ (∀ j : Fin 3, cone lambda H q (7,j) = 0) := by
  obtain ⟨f0, hf, hclass, H, hH, hae, hs, hXi⟩ :=
    Input1DiskResidualCone.cone_package hER lambda hCP2 z hEig
  exact ⟨f0, hf, hclass, H, hH, hae, hs, hXi,
    Input1StepAVanishing.stepA lambda hl hu z f0 hf hclass H hae hs hXi⟩

theorem spectral_exclusion (hER : DiskEllipticRegularity) (hCP2 : AngularSquareInDiskCoordinates)
    (hrem : RemainingRowsVanishing) : KerRealPositiveIntervalImports941.SourceISpecPositive941 :=
  Input1SameClass.spectral_exclusion hER hCP2 (smoothConeVanishing_of_remaining hrem)

theorem core_lower_bound (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (hER : DiskEllipticRegularity) (hCP2 : AngularSquareInDiskCoordinates)
    (hrem : RemainingRowsVanishing) (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1ReviewedLowerBound.core_lower_bound hReg hER hCP2 (smoothConeVanishing_of_remaining hrem) d

end Input1StepALowerBound
#print axioms Input1StepALowerBound.stepA_of_eigenvector
#print axioms Input1StepALowerBound.spectral_exclusion
#print axioms Input1StepALowerBound.core_lower_bound
