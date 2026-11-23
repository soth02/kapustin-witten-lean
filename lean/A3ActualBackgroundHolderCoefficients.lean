import A3ActualBackgroundHolderRatio
import FrameConnectionSmoothness
import OrdinaryCollarDecomposition
noncomputable section
namespace KWA3ActualBackgroundHolderCoefficients
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWA3RotationPhysical KWA3RotationSmooth
open KWA3ActualBackgroundHolderRatio KWOrdinaryCollarDecomposition
open KWA4BoundaryPhase Set
open scoped ContDiff

theorem theta_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (a i : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q=>theta d s q a i) := by
  have hf := KWTargetFrameSmoothness.frame_smooth d hd s (fun q=>(hg.2.2.2.2.2.2 q).2)
  have hp : ContDiff ℝ (∞ : WithTop ℕ∞) (psi d s) := (KWTargetBentSmoothness.joint_psi_smooth d hd).comp
    ((contDiff_const (c:=s)).prodMk contDiff_id)
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q=>column d s q i) :=
    (hp.fderiv_right (by simp)).clm_apply contDiff_const
  unfold theta dot
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hf j) a).mul (contDiff_pi.mp hc j)

theorem phase_fields_smooth (d : Data) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (boundaryT1 d) (ordinaryBoundary d) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (boundaryT2 d) (ordinaryBoundary d) := by
  have hc := (phase_smooth d).1
  have hs := (phase_smooth d).2
  have h1 : boundaryT1 d=(fun q=>![0,phaseC d q,phaseS d q]) := by
    funext q k
    fin_cases k <;> simp [boundaryT1,phaseC,phaseS,M1,div_eq_mul_inv,mul_comm]
  have h2 : boundaryT2 d=(fun q=>![0,-phaseS d q,phaseC d q]) := by
    funext q k
    fin_cases k <;> simp [boundaryT2,phaseC,phaseS,M2,div_eq_mul_inv,mul_comm]
  rw [h1,h2]
  constructor <;> apply contDiffOn_pi.mpr <;> intro i
  · fin_cases i <;> first | exact contDiffOn_const | exact hc | exact hs
  · fin_cases i <;> first | exact contDiffOn_const | exact hs.neg | exact hc

def normalCoefficient (d : Data) (s : Amplitude) (p : Point) : Fields :=
  fun i=>extendCovector (theta d s (boundaryPoint p) 0) i • T
def exponentialCoefficient (d : Data) (s : Amplitude) (p : Point) : Fields :=
  fun i=>extendCovector (theta d s (boundaryPoint p) 1) i • boundaryT1 d (boundaryPoint p)+
    extendCovector (theta d s (boundaryPoint p) 2) i • boundaryT2 d (boundaryPoint p)
def spinCoefficient (d : Data) (s : Amplitude) (p : Point) : Fields :=
  perpendicularSpin d s (boundaryPoint p)

theorem extended_theta_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (a : Fin 3) (i : Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p=>extendCovector (theta d s (boundaryPoint p) a) i) := by
  fin_cases i
  · exact (theta_smooth d hd s hg a 0).comp boundaryPoint_smooth
  · exact (theta_smooth d hd s hg a 1).comp boundaryPoint_smooth
  · exact (theta_smooth d hd s hg a 2).comp boundaryPoint_smooth
  · exact contDiff_const

theorem coefficient_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (normalCoefficient d s) (ordinaryCylinder d) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (exponentialCoefficient d s) (ordinaryCylinder d) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (spinCoefficient d s) (ordinaryCylinder d) := by
  have h1 := (phase_fields_smooth d).1.comp boundaryPoint_smooth.contDiffOn (fun _ hp=>hp)
  have h2 := (phase_fields_smooth d).2.comp boundaryPoint_smooth.contDiffOn (fun _ hp=>hp)
  have homega (a b : Fin 3) (i : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p=>extendCovector (omega d s (boundaryPoint p) a b) i) := by
    fin_cases i
    · exact (KWTargetFrameConnectionSmoothness.omega_smooth d hd s hg a b 0).comp boundaryPoint_smooth
    · exact (KWTargetFrameConnectionSmoothness.omega_smooth d hd s hg a b 1).comp boundaryPoint_smooth
    · exact (KWTargetFrameConnectionSmoothness.omega_smooth d hd s hg a b 2).comp boundaryPoint_smooth
    · exact contDiff_const
  refine ⟨?_,?_,?_⟩
  · apply contDiffOn_pi.mpr
    intro i
    exact (extended_theta_smooth d hd s hg 0 i).contDiffOn.smul contDiffOn_const
  · apply contDiffOn_pi.mpr
    intro i
    exact ((extended_theta_smooth d hd s hg 1 i).contDiffOn.smul h1).add
      ((extended_theta_smooth d hd s hg 2 i).contDiffOn.smul h2)
  · apply contDiffOn_pi.mpr
    intro i
    exact ((homega 1 0 i).contDiffOn.smul h2).add ((homega 0 2 i).contDiffOn.smul h1)

end KWA3ActualBackgroundHolderCoefficients
