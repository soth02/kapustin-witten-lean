import OrdinaryDirections
import JointApproximation

/-! Actual frame coefficients of the reference collar, obtained by contraction
with the genuine inverse-derived directions. The Higgs coefficients equal the
fixed scalar reconstruction. The connection retains both scalar-gradient and
regularized spin terms, with their literal signs. No field identity is assumed. -/
noncomputable section
namespace KWOrdinaryFrameFields
open KWTargetApproximation KWTargetPerturbation KWOrdinaryDirections
open KWStaticKWReconstruction (gradient)
open KWStaticKWAlgebra (Fields)
open scoped ContDiff

def frameDirection (d : Data) (s : Amplitude) (p : Point) : Fin 4 → Point :=
  ![direction4 d s p 0,direction4 d s p 1,direction4 d s p 2,coordinateVector 3]

def frameRead (d : Data) (s : Amplitude) (A : Field) : Field :=
  fun p i=>∑j:Fin 4,frameDirection d s p i j • A p j

def frameOmega (d : Data) (s : Amplitude) (p : Point) (a b : Fin 3) : Fin 4 → ℝ :=
  ![directionalOmega d s p a b 0,directionalOmega d s p a b 1,
    directionalOmega d s p a b 2,0]

def connectionCoefficients (d : Data) (s : Amplitude) : Field :=
  fun p i=>
    (frameDirection d s p i 1*gradient (U d) 1 p-
      frameDirection d s p i 2*gradient (U d) 0 p) • T+
    (frameOmega d s p 1 0 i/distanceProduct d p) • M2 d p+
    frameOmega d s p 2 1 i • T+
    (frameOmega d s p 0 2 i/distanceProduct d p) • M1 d p

private theorem read_theta (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (b : Fin 3) (i : Fin 4) :
    (∑j:Fin 4, frameDirection d s p i j*extendCovector (theta d s (boundaryPoint p) b) j)=
      if i=b.castSucc then 1 else 0 := by
  fin_cases i
  · have h:=theta_duality d hd s hg p b 0
    fin_cases b <;> simpa [frameDirection,extendCovector,Fin.sum_univ_succ,direction,boundaryPoint,
      mul_comm,eq_comm] using h
  · have h:=theta_duality d hd s hg p b 1
    fin_cases b <;> simpa [frameDirection,extendCovector,Fin.sum_univ_succ,direction,boundaryPoint,
      mul_comm,eq_comm] using h
  · have h:=theta_duality d hd s hg p b 2
    fin_cases b <;> simpa [frameDirection,extendCovector,Fin.sum_univ_succ,direction,boundaryPoint,
      mul_comm,eq_comm] using h
  · fin_cases b <;> simp [frameDirection,coordinateVector,Pi.single_apply,extendCovector,
      Fin.sum_univ_succ]

private theorem read_omega (d : Data) (s : Amplitude) (p : Point)
    (a b : Fin 3) (i : Fin 4) :
    (∑j:Fin 4,frameDirection d s p i j*extendCovector (omega d s (boundaryPoint p) a b) j)=
      frameOmega d s p a b i := by
  fin_cases i <;> simp [frameDirection,frameOmega,directionalOmega,direction,boundaryPoint,
    coordinateVector,Pi.single_apply,extendCovector,Fin.sum_univ_succ]

/-- All four actual Higgs coefficients in the orthonormal frame are exactly
the fixed scalar/polynomial reconstruction, independent of the amplitudes. -/
theorem higgs_frame_read (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) :
    frameRead d s (collar d s).2=(staticBackground d).2 := by
  funext p
  have hread (i : Fin 4) : frameRead d s (collar d s).2 p i=
      (∑j:Fin 4,frameDirection d s p i j*extendCovector (theta d s (boundaryPoint p) 0) j) •
        (gradient (U d) 2 p • T)+
      (∑j:Fin 4,frameDirection d s p i j*extendCovector (theta d s (boundaryPoint p) 1) j) •
        (Real.exp (-U d p) • M1 d p)+
      (∑j:Fin 4,frameDirection d s p i j*extendCovector (theta d s (boundaryPoint p) 2) j) •
        (Real.exp (-U d p) • M2 d p) := by
    ext k
    simp [frameRead,collar,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,
      Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_add,mul_assoc,mul_left_comm,mul_comm]
  ext i k
  rw [hread,read_theta d hd s hg,read_theta d hd s hg,read_theta d hd s hg]
  fin_cases i <;> fin_cases k <;>
    simp [staticBackground,KWStaticKWReconstruction.higgs,KWStaticKWDerivatives.reconstructedPhi,
      KWStaticKWAlgebra.staticPhi,M1,M2,T,Pi.smul_apply,Pi.add_apply]

/-- Exact actual connection read: Araw=Uw dx-Ux dw. No ordinary/root exclusion
or scalar PDE is needed for this totalized algebraic identity. -/
theorem connection_frame_read (d : Data) (s : Amplitude) :
    frameRead d s (collar d s).1=connectionCoefficients d s := by
  funext p
  have hread (i : Fin 4) : frameRead d s (collar d s).1 p i=
      (frameDirection d s p i 1*gradient (U d) 1 p-
        frameDirection d s p i 2*gradient (U d) 0 p) • T+
      ((∑j:Fin 4,frameDirection d s p i j*extendCovector (omega d s (boundaryPoint p) 1 0) j)/
        distanceProduct d p) • M2 d p+
      (∑j:Fin 4,frameDirection d s p i j*extendCovector (omega d s (boundaryPoint p) 2 1) j) • T+
      ((∑j:Fin 4,frameDirection d s p i j*extendCovector (omega d s (boundaryPoint p) 0 2) j)/
        distanceProduct d p) • M1 d p := by
    ext k
    fin_cases k <;>
      simp [frameRead,collar,staticBackground,KWStaticKWReconstruction.connection,
        KWStaticKWDerivatives.reconstructedA,KWStaticKWAlgebra.staticA,
        M1,M2,T,Fin.sum_univ_succ,Pi.smul_apply,Pi.add_apply] <;> ring
  ext i k
  rw [hread,read_omega,read_omega,read_omega]
  rfl

/-- Smoothness of the actual full inverse-derived frame directions, including
the normal direction. It follows from the constructed smooth geometry. -/
theorem frame_direction_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (frameDirection d s) := by
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞) (boundaryPoint : Point → BoundaryPoint) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> exact contDiff_apply ℝ ℝ _
  have hphysical (a : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>physicalFrame d s p a) := by
    have h := (KWOrdinaryFrameConnection.frame_vector_smooth d hd s hg a).comp hb
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>frame d s (boundaryPoint p) a 0)
      exact (contDiff_apply ℝ ℝ 0).comp h
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>frame d s (boundaryPoint p) a 1)
      exact (contDiff_apply ℝ ℝ 1).comp h
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>frame d s (boundaryPoint p) a 2)
      exact (contDiff_apply ℝ ℝ 2).comp h
    · exact contDiff_const
  have hinv : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p=>fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p)) :=
    (hg.2.2.2.1.fderiv_right (by simp)).comp hg.2.2.1
  have he (a : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>direction4 d s p a) :=
    hinv.clm_apply (hphysical a)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2
  · exact contDiff_const

theorem frame_read_differentiableAt (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (A : Field) (p : Point) (hA : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (frameRead d s A) p := by
  have he := (frame_direction_smooth d hd s hg).differentiable (by norm_num) p
  apply differentiableAt_pi.mpr
  intro i
  apply DifferentiableAt.sum
  intro j _
  exact (differentiableAt_pi.mp (differentiableAt_pi.mp he i) j).smul
    (differentiableAt_pi.mp hA j)

/-- The actual collar supplies both differentiability premises needed by the
physical field/jet reconstruction. No scalar derivative beyond its supplied
smoothness, no field identity, and no source bound is imported. -/
theorem collar_reads_differentiableAt (d : Data) (hd : ValidData d)
    (hs : KWMinimumTarget.ScalarSmooth d) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) (hp : p∈halfSpace) :
    DifferentiableAt ℝ (frameRead d s (collar d s).1) p ∧
      DifferentiableAt ℝ (frameRead d s (collar d s).2) p := by
  have hc := (KWTargetJointApproximation.collar_joint_smooth_at d hd hs s p hg hp).comp p
    (contDiffAt_const.prodMk contDiffAt_id)
  have hcd := hc.differentiableAt (by norm_num)
  exact ⟨frame_read_differentiableAt d hd s hg _ p hcd.fst,
    frame_read_differentiableAt d hd s hg _ p hcd.snd⟩

end KWOrdinaryFrameFields
