import A1ActualCoefficients
import BentBoundaryPullback
import JointApproximation
import ApproximationSpatialSupport

/-! Exact recovery of the physical background at the moved point. -/
noncomputable section
namespace KWA1BackgroundTransport
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWAlignedAugmentedSource KWA1PullbackJets
open scoped ContDiff Topology
open Filter Set

def alignedBackground (d:Data) (s:Amplitude) (p:Point) : Fields×Fields :=
  correctionValue (correctionPullback (alignment d s) (approximation d s)) p

private theorem coordinate_expansion (v:Point) :
    ∑j:Fin 4,v j • coordinateVector j=v := by
  ext i
  simp [coordinateVector,Pi.single_apply,Finset.sum_apply,Pi.smul_apply]

theorem recover_forward_value (F:Point→Point) (A:Field) (p:Point)
    (hf:Function.Bijective F) (hd:DifferentiableAt ℝ F p)
    (hi:DifferentiableAt ℝ (Function.invFun F) (F p)) :
    valuePull (jacobian (Function.invFun F) (F p)) (oneFormPullback F A p)=A (F p) := by
  have hv:Function.invFun F (F p)=p:=Function.leftInverse_invFun hf.injective p
  have he:(fun q=>F (Function.invFun F q))=id :=
    funext (Function.rightInverse_invFun hf.surjective)
  have hd':DifferentiableAt ℝ F (Function.invFun F (F p)):=by simpa [hv] using hd
  have hder:(fderiv ℝ F p).comp (fderiv ℝ (Function.invFun F) (F p))=
      ContinuousLinearMap.id ℝ Point := by
    have hh:=(hd'.hasFDerivAt.comp (F p) hi.hasFDerivAt).fderiv
    change fderiv ℝ (fun q=>F (Function.invFun F q)) (F p)=_ at hh
    rw [he] at hh
    simpa [hv] using hh.symm
  have hc (i l:Fin 4):
      (∑j:Fin 4,(fderiv ℝ (Function.invFun F) (F p) (coordinateVector i)) j *
        (fderiv ℝ F p (coordinateVector j)) l)=coordinateVector i l := by
    have hh:=congrArg (fun L:Point→L[ℝ]Point=>L (coordinateVector i)) hder
    change (fderiv ℝ F p) (fderiv ℝ (Function.invFun F) (F p) (coordinateVector i))=coordinateVector i at hh
    rw [←coordinate_expansion (fderiv ℝ (Function.invFun F) (F p) (coordinateVector i)),map_sum] at hh
    have hvv:=congrFun hh l
    simpa [map_smul,Finset.sum_apply,Pi.smul_apply] using hvv
  ext i k
  simp only [valuePull,oneFormPullback,jacobian,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←mul_assoc,←Finset.sum_mul,hc]
  simp [coordinateVector,Pi.single_apply]

/-- No background regularity or PDE is needed for this pointwise recovery.
The physical background is evaluated at F(p), not at p. -/
theorem physical_background_recovery (d:Data) (s:Amplitude)
    (hg:ValidGeometry d s) (p:Point) :
    (valuePull (jacobian (Function.invFun (alignment d s)) (alignment d s p))
        (alignedBackground d s p).1,
      valuePull (jacobian (Function.invFun (alignment d s)) (alignment d s p))
        (alignedBackground d s p).2)=
      correctionValue (approximation d s) (alignment d s p) := by
  have hf:=hg.2.2.2.2.1.differentiable (by simp)
  have hi:=hg.2.2.2.2.2.1.differentiable (by simp)
  exact Prod.ext (recover_forward_value _ _ p hg.2.1 (hf p) (hi _))
    (recover_forward_value _ _ p hg.2.1 (hf p) (hi _))

theorem aligned_background_zero (d:Data) (p:Point) :
    alignedBackground d 0 p=correctionValue (staticBackground d) p := by
  simp [alignedBackground,approximation_zero,aligned_zero_pullback]

theorem alignment_low_near (d:Data) (hd:ValidData d) (s:Amplitude)
    (p:Point) (hp:p 3≤d.Y) :
    alignment d s =ᶠ[𝓝 p] collarMap d s := by
  have hY:0<d.Y:=hd.2.2.2.2.1
  have ht:p 3<3*d.Y:=by linarith
  have hnear:∀ᶠq:Point in 𝓝 p,q 3<3*d.Y:=
    (isOpen_lt (continuous_apply 3) continuous_const).mem_nhds ht
  apply hnear.mono
  intro q hq
  have hc: d.heightCutoff (q 3)=1:=(hd.2.2.2.2.2.2.2.2.2.2 (q 3)).2.2.1 hq.le
  simp [alignment,collarMap,hc]

theorem aligned_background_low (d:Data) (hd:ValidData d) (s:Amplitude)
    (hg:ValidGeometry d s) (p:Point) (hp:p 3≤d.Y) :
    alignedBackground d s p=correctionValue (collar d s) p := by
  have he:=alignment_low_near d hd s p hp
  have hv:=he.self_of_nhds
  have hD:=he.fderiv_eq (𝕜:=ℝ)
  have hx:alignedBackground d s p=
      correctionValue (correctionPullback (collarMap d s) (approximation d s)) p := by
    apply Prod.ext <;> ext i k <;>
      simp only [alignedBackground,correctionValue,correctionPullback,oneFormPullback,hv,hD]
  exact hx.trans (KWTargetBentBoundaryPullback.approximation_low_pullback d s hd hg p hp)

theorem low_physical_recovery (d:Data) (hd:ValidData d) (s:Amplitude)
    (hg:ValidGeometry d s) (p:Point) (hp:p 3≤d.Y) :
    correctionValue (approximation d s) (alignment d s p)=
      (valuePull (jacobian (Function.invFun (alignment d s)) (alignment d s p))
        ((collar d s).1 p),
       valuePull (jacobian (Function.invFun (alignment d s)) (alignment d s p))
        ((collar d s).2 p)) := by
  have h:=physical_background_recovery d s hg p
  rw [aligned_background_low d hd s hg p hp] at h
  exact h.symm

theorem alignment_outside (d:Data) (hd:ValidData d) (s:Amplitude) (p:Point)
    (hp:boundaryPoint p∉KWTargetBentSupport.window d ∨ 4*d.Y≤p 3) :
    alignment d s p=p := by
  rcases hp with hp|hp
  · have hq:=sub_eq_zero.mp (KWTargetBentSupport.displacement_zero_outside d hd
      ((d.heightCutoff (p 3)) • s) (boundaryPoint p) hp)
    simp only [alignment,hq]
    ext i;fin_cases i <;> rfl
  · have hc:d.heightCutoff (p 3)=0:=(hd.2.2.2.2.2.2.2.2.2.2 (p 3)).2.2.2 hp
    simp only [alignment,hc,zero_smul,psi_zero,id_eq]
    ext i;fin_cases i <;> rfl

/-- Outside the actual compact support both the physical evaluation and the
alignment are exactly static, not merely small. -/
theorem physical_background_outside (d:Data) (hd:ValidData d) (s:Amplitude)
    (hg:ValidGeometry d s) (p:Point)
    (hp:boundaryPoint p∉KWTargetBentSupport.window d ∨ 4*d.Y≤p 3) :
    correctionValue (approximation d s) (alignment d s p)=
      correctionValue (staticBackground d) p := by
  rw [alignment_outside d hd s p hp]
  rcases hp with hp|hp
  · exact KWTargetApproximationSpatialSupport.approximation_outside d hd s hg p hp
  · apply KWTargetApproximationSupport.approximation_high d hd s p
    have hY:0<d.Y:=hd.2.2.2.2.1
    linarith

end KWA1BackgroundTransport
