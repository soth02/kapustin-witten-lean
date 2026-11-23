import A4NahmRotation
import A3RotationHolder

noncomputable section
namespace KWA3RotationSmooth
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4FrameExtraction KWA4BoundaryPhase KWA4NahmRotation
open KWA3RotationHolder KWA3HolderSpace Set
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

/-- The literal polynomial phase is smooth off its zeros. There is no
choice of argument or half-angle in this global real pair. -/
theorem phase_smooth (d : Data) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (phaseC d) (ordinaryBoundary d) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (phaseS d) (ordinaryBoundary d) := by
  have hf : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun q : BoundaryPoint => Pr d (extendPoint q 0)) (ordinaryBoundary d) := by
    simp only [real_formula,extendPoint,Matrix.cons_val_one,Matrix.cons_val_two]
    change ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun q : BoundaryPoint => q 1^2-q 2^2-d.a^2) (ordinaryBoundary d)
    exact (((contDiff_apply ℝ ℝ (1:Fin 3)).pow 2).sub
      ((contDiff_apply ℝ ℝ (2:Fin 3)).pow 2) |>.sub contDiff_const).contDiffOn
  have hg : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun q : BoundaryPoint => Pi d (extendPoint q 0)) (ordinaryBoundary d) := by
    simp only [imag_formula,extendPoint,Matrix.cons_val_one,Matrix.cons_val_two]
    change ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun q : BoundaryPoint => 2*q 1*q 2) (ordinaryBoundary d)
    exact ((contDiff_const.mul (contDiff_apply ℝ ℝ (1:Fin 3))).mul
      (contDiff_apply ℝ ℝ (2:Fin 3))).contDiffOn
  have hm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (boundaryModulus d) (ordinaryBoundary d) := by
    apply ((hf.pow 2).add (hg.pow 2)).sqrt
    intro q hq hz
    have hq' : 0 < boundaryModulus d q := hq
    simp [boundaryModulus,hz] at hq'
  exact ⟨hf.div hm (fun q hq => ne_of_gt hq),hg.div hm (fun q hq => ne_of_gt hq)⟩

theorem ordinary_open (d : Data) : IsOpen (ordinaryBoundary d) := by
  have hf : Continuous (fun q : BoundaryPoint => Pr d (extendPoint q 0)) := by
    simp only [real_formula,extendPoint,Matrix.cons_val_one,Matrix.cons_val_two]
    change Continuous (fun q : BoundaryPoint => q 1^2-q 2^2-d.a^2)
    fun_prop
  have hg : Continuous (fun q : BoundaryPoint => Pi d (extendPoint q 0)) := by
    simp only [imag_formula,extendPoint,Matrix.cons_val_one,Matrix.cons_val_two]
    change Continuous (fun q : BoundaryPoint => 2*q 1*q 2)
    fun_prop
  exact isOpen_lt continuous_const ((hf.pow 2 |>.add (hg.pow 2)).sqrt)

theorem nahmRotation_smooth (d : Data) (s : Amplitude)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s)) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (nahmRotation d s) (ordinaryBoundary d) := by
  have hphase := phase_smooth d
  have hp : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun q => phaseMatrix (phaseC d q) (phaseS d q)) (ordinaryBoundary d) := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp only [phaseMatrix,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons] <;>
      first | exact hphase.1 | exact hphase.2 | exact hphase.2.neg | exact contDiffOn_const
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ (∞ : WithTop ℕ∞)
    (fun q => ∑ k, phaseMatrix (phaseC d q) (phaseS d q) i k * frameMatrix3 d s q j k)
      (ordinaryBoundary d)
  apply ContDiffOn.sum
  intro k _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hp i) k).mul
    (contDiff_pi.mp (contDiff_pi.mp hQ j) k).contDiffOn

/-- One geometry radius makes the actual global adjoint rotation smooth.
This says nothing about existence of a global SU2 half-phase lift. -/
theorem small_nahmRotation_smooth (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (nahmRotation d s) (ordinaryBoundary d) := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  exact ⟨rho,hrho,fun s hs => nahmRotation_smooth d s (hg s hs).2.1⟩

end KWA3RotationSmooth
