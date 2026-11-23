import A4LoopGauge
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace KWA4BoundaryPhase
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary Set

def phaseC (d : Data) (q : BoundaryPoint) : ℝ := Pr d (extendPoint q 0)/boundaryModulus d q
def phaseS (d : Data) (q : BoundaryPoint) : ℝ := Pi d (extendPoint q 0)/boundaryModulus d q
def localPhaseRate (d : Data) (gamma : OrdinaryLoop d) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, phaseDifferential d (gamma.segment j t) i *
    (derivWithin (gamma.segment j) (Icc (0:ℝ) 1) t) i

theorem real_formula (d : Data) (p : Point) : Pr d p = p 1^2-p 2^2-d.a^2 := by
  simp [Pr,roots,KWScalarCoordinateBridge.polyRe,KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor]
  ring

theorem imag_formula (d : Data) (p : Point) : Pi d p = 2*p 1*p 2 := by
  simp [Pi,roots,KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor]
  ring

theorem phase_unit (d : Data) (q : BoundaryPoint) (hq : q ∈ ordinaryBoundary d) :
    phaseC d q^2+phaseS d q^2=1 := by
  have hr : boundaryModulus d q ≠ 0 := ne_of_gt hq
  have hs : (boundaryModulus d q)^2 = (Pr d (extendPoint q 0))^2+(Pi d (extendPoint q 0))^2 :=
    Real.sq_sqrt (by positivity)
  unfold phaseC phaseS
  field_simp [hr]
  exact hs.symm

theorem phase_regular (d : Data) :
    ContDiffOn ℝ 1 (phaseC d) (ordinaryBoundary d) ∧
    ContDiffOn ℝ 1 (phaseS d) (ordinaryBoundary d) := by
  have hf : ContDiffOn ℝ 1 (fun q : BoundaryPoint => Pr d (extendPoint q 0)) (ordinaryBoundary d) := by
    simp only [real_formula,extendPoint,Matrix.cons_val_one,Matrix.cons_val_two]
    change ContDiffOn ℝ 1 (fun q : BoundaryPoint => q 1^2-q 2^2-d.a^2) (ordinaryBoundary d)
    exact (((contDiff_apply ℝ ℝ (1:Fin 3)).pow 2).sub ((contDiff_apply ℝ ℝ (2:Fin 3)).pow 2) |>.sub contDiff_const).contDiffOn
  have hg : ContDiffOn ℝ 1 (fun q : BoundaryPoint => Pi d (extendPoint q 0)) (ordinaryBoundary d) := by
    simp only [imag_formula,extendPoint,Matrix.cons_val_one,Matrix.cons_val_two]
    change ContDiffOn ℝ 1 (fun q : BoundaryPoint => 2*q 1*q 2) (ordinaryBoundary d)
    exact ((contDiff_const.mul (contDiff_apply ℝ ℝ (1:Fin 3))).mul (contDiff_apply ℝ ℝ (2:Fin 3))).contDiffOn
  have hm : ContDiffOn ℝ 1 (boundaryModulus d) (ordinaryBoundary d) := by
    apply ((hf.pow 2).add (hg.pow 2)).sqrt
    intro q hq hz
    have hq' : 0 < boundaryModulus d q := hq
    simp [boundaryModulus,hz] at hq'
  exact ⟨hf.div hm (fun q hq => ne_of_gt hq),hg.div hm (fun q hq => ne_of_gt hq)⟩

end KWA4BoundaryPhase


