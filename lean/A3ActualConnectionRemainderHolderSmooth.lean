import A3ActualBackgroundHolderChart
import A3ActualSourceHolderFixedData
noncomputable section
namespace KWA3ActualConnectionRemainderHolderSmooth
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWActualLeadingSource KWOrdinaryFrameFields KWOrdinaryDirections
open KWTargetOrdinaryTrace KWA3ActualBackgroundHolderRatio KWA3ActualBackgroundHolderCoefficients
open KWA3RotationPhysical Set
open scoped ContDiff

theorem frame_omega_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (a b : Fin 3) (i : Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>frameOmega d s p a b i) := by
  have he : (fun p=>frameOmega d s p a b i)=
      (fun p=>∑j:Fin 3,frameDirection d s p i j.castSucc*omega d s (boundaryPoint p) a b j) := by
    funext p
    fin_cases i <;> simp [frameOmega,directionalOmega,direction,frameDirection,boundaryPoint,
      coordinateVector,Pi.single_apply,Fin.sum_univ_three]
  rw [he]
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp (frame_direction_smooth d hd s hg) i) j.castSucc).mul
    ((KWTargetFrameConnectionSmoothness.omega_smooth d hd s hg a b j).comp boundaryPoint_smooth)

theorem reference_tangential_smooth (d : Data) (j : Fin 2) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun p=>referenceTangential d (boundaryPoint p) j) (ordinaryCylinder d) := by
  have hr : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Point=>(p 1)^2-(p 2)^2-d.a^2) :=
    (((contDiff_apply ℝ ℝ 1).pow 2).sub ((contDiff_apply ℝ ℝ 2).pow 2)).sub contDiff_const
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Point=>2*p 1*p 2) :=
    (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).mul (contDiff_apply ℝ ℝ 2)
  have hn (p : Point) (hp : p∈ordinaryCylinder d) :
      ((p 1)^2-(p 2)^2-d.a^2)^2+(2*p 1*p 2)^2≠0 := by
    have hm : 0<boundaryModulus d (boundaryPoint p) := hp
    change 0<Real.sqrt _ at hm
    rw [Real.sqrt_pos] at hm
    convert ne_of_gt hm using 1
    simp [Pr,Pi,roots,KWScalarCoordinateBridge.polyRe,KWScalarCoordinateBridge.polyIm,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,extendPoint,boundaryPoint]
    ring
  fin_cases j
  · exact ((hr.mul (contDiff_const.mul (contDiff_apply ℝ ℝ 1))).add
      (hb.mul (contDiff_const.mul (contDiff_apply ℝ ℝ 2)))).contDiffOn.div
      ((hr.pow 2).add (hb.pow 2)).contDiffOn hn
  · exact ((hr.mul (contDiff_const.mul (contDiff_apply ℝ ℝ 2))).add
      (hb.mul (contDiff_const.mul (contDiff_apply ℝ ℝ 1)))).contDiffOn.div
      ((hr.pow 2).add (hb.pow 2)).contDiffOn hn

def gradientCoefficient (d : Data) (s : Amplitude) (j : Fin 3) (p : Point) : Fields :=
  fun i=>(if j=1 then frameDirection d s p i 1 else
    if j=0 then -frameDirection d s p i 2 else 0) • KWTargetApproximation.T
def ratioSpin (d : Data) (s : Amplitude) (p : Point) : Fields :=
  fun i=>frameOmega d s p 1 0 i • boundaryT2 d (boundaryPoint p)+
    frameOmega d s p 0 2 i • boundaryT1 d (boundaryPoint p)

theorem finite_coefficients_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) :
    (∀j,ContDiffOn ℝ (∞ : WithTop ℕ∞) (gradientCoefficient d s j) (ordinaryCylinder d)) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (ratioSpin d s) (ordinaryCylinder d) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (leadingConnection d s) (ordinaryCylinder d) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun p=>KWOrdinaryLeadingCancellation.triple (phaseC d p) (phaseS d p)) (ordinaryCylinder d) := by
  have hf := frame_direction_smooth d hd s hg
  have ht1 := (phase_fields_smooth d).1.comp boundaryPoint_smooth.contDiffOn (fun _ hp=>hp)
  have ht2 := (phase_fields_smooth d).2.comp boundaryPoint_smooth.contDiffOn (fun _ hp=>hp)
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    apply contDiffOn_pi.mpr
    intro i
    fin_cases j
    · exact (contDiff_pi.mp (contDiff_pi.mp hf i) 2).neg.contDiffOn.smul contDiffOn_const
    · exact (contDiff_pi.mp (contDiff_pi.mp hf i) 1).contDiffOn.smul contDiffOn_const
    · change ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun _ : Point=>(0:ℝ) • KWTargetApproximation.T) _
      exact contDiffOn_const
  · apply contDiffOn_pi.mpr
    intro i
    exact ((frame_omega_smooth d hd s hg 1 0 i).contDiffOn.smul ht2).add
      ((frame_omega_smooth d hd s hg 0 2 i).contDiffOn.smul ht1)
  · have he : leadingConnection d s=(fun p i=>
        (frameDirection d s p i 1*referenceTangential d (boundaryPoint p) 1-
          frameDirection d s p i 2*referenceTangential d (boundaryPoint p) 0) • KWTargetApproximation.T+
        frameOmega d s p 1 0 i • boundaryT2 d (boundaryPoint p)+
        frameOmega d s p 2 1 i • KWTargetApproximation.T+
        frameOmega d s p 0 2 i • boundaryT1 d (boundaryPoint p)) := by
      funext p i; exact leading_connection_formula d s p i
    rw [he]
    apply contDiffOn_pi.mpr
    intro i
    exact (((((contDiff_pi.mp (contDiff_pi.mp hf i) 1).contDiffOn.mul (reference_tangential_smooth d 1)).sub
      ((contDiff_pi.mp (contDiff_pi.mp hf i) 2).contDiffOn.mul (reference_tangential_smooth d 0))).smul
      contDiffOn_const).add ((frame_omega_smooth d hd s hg 1 0 i).contDiffOn.smul ht2) |>.add
      ((frame_omega_smooth d hd s hg 2 1 i).contDiffOn.smul contDiffOn_const)).add
      ((frame_omega_smooth d hd s hg 0 2 i).contDiffOn.smul ht1)
  · have he : (fun p=>KWOrdinaryLeadingCancellation.triple (phaseC d p) (phaseS d p))=
        (fun p=>![KWTargetApproximation.T,boundaryT1 d (boundaryPoint p),boundaryT2 d (boundaryPoint p),0]) := by
      funext p
      have hPr : Pr d (extendPoint (boundaryPoint p) 0)=Pr d p := rfl
      have hPi : Pi d (extendPoint (boundaryPoint p) 0)=Pi d p := rfl
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [KWOrdinaryLeadingCancellation.triple,phaseC,phaseS,boundaryT1,boundaryT2,
          M1,M2,KWTargetApproximation.T,KWTargetFermiResidual.T,div_eq_mul_inv,mul_comm,hPr,hPi]
    rw [he]
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i <;> first | exact contDiffOn_const | exact ht1 | exact ht2

end KWA3ActualConnectionRemainderHolderSmooth
