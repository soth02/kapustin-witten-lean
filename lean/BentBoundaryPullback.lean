import BoundaryConclusions

/-! Actual cancellation of the physical collar pushforward by its chart
pullback. This is a finite Jacobian identity, not a boundary trace theorem. -/
noncomputable section
namespace KWTargetBentBoundaryPullback
open KWTargetPerturbation KWTargetApproximation
open scoped ContDiff

private theorem coordinate_expansion (v : Point) :
    ∑ j : Fin 4, v j • coordinateVector j = v := by
  ext i
  simp [coordinateVector,Pi.single_apply,Finset.sum_apply,Pi.smul_apply]

theorem inverse_pullback (F : Point → Point) (A : Field) (p : Point)
    (hf : Function.Bijective F) (hd : DifferentiableAt ℝ F p)
    (hi : DifferentiableAt ℝ (Function.invFun F) (F p)) :
    oneFormPullback F (oneFormPullback (Function.invFun F) A) p=A p := by
  have hv : Function.invFun F (F p)=p := Function.leftInverse_invFun hf.injective p
  have he : (fun q=>Function.invFun F (F q))=id :=
    funext (Function.leftInverse_invFun hf.injective)
  have hder : (fderiv ℝ (Function.invFun F) (F p)).comp (fderiv ℝ F p)=
      ContinuousLinearMap.id ℝ Point := by
    have hh := (hi.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun q=>Function.invFun F (F q)) p=_ at hh
    rw [he] at hh
    simpa using hh.symm
  have hc (i l : Fin 4) :
      (∑ j : Fin 4, (fderiv ℝ F p (coordinateVector i)) j *
        (fderiv ℝ (Function.invFun F) (F p) (coordinateVector j)) l)=coordinateVector i l := by
    have hh := congrArg (fun L : Point →L[ℝ] Point => L (coordinateVector i)) hder
    change (fderiv ℝ (Function.invFun F) (F p)) (fderiv ℝ F p (coordinateVector i))=coordinateVector i at hh
    rw [← coordinate_expansion (fderiv ℝ F p (coordinateVector i)),map_sum] at hh
    have hvv := congrFun hh l
    simpa [map_smul,Finset.sum_apply,Pi.smul_apply] using hvv
  ext i k
  simp only [oneFormPullback,hv,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,hc]
  simp [coordinateVector,Pi.single_apply]

theorem physical_collar_pullback (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    correctionValue (correctionPullback (collarMap d s) (physicalCollar d s)) p =
      correctionValue (collar d s) p := by
  have hf := hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top)
  have hi := hg.2.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top)
  exact Prod.ext (inverse_pullback _ _ p hg.1 hf.differentiableAt hi.differentiableAt)
    (inverse_pullback _ _ p hg.1 hf.differentiableAt hi.differentiableAt)

/-- Below the actual interpolation plateau, the approximation equals the
physical collar exactly; the distinct alignment cutoff is not substituted. -/
theorem approximation_low (d : Data) (s : Amplitude) (hv : ValidData d)
    (p : Point) (hp : p 3≤d.Y) :
    correctionValue (approximation d s) p=correctionValue (physicalCollar d s) p := by
  rcases hv with ⟨ha,hr1,hr12,hr2,hY,hprof,hcut,heta,hchi,hetaProps,hchiProps⟩
  have he := (hetaProps (p 3)).2.2.1 hp
  simp [correctionValue,approximation,he]

/-- Exact low-collar pullback cancellation for the actual approximation.
A boundary limit can now be analyzed on the explicit collar coefficients. -/
theorem approximation_low_pullback (d : Data) (s : Amplitude)
    (hv : ValidData d) (hg : ValidGeometry d s) (p : Point) (hp : p 3≤d.Y) :
    correctionValue (correctionPullback (collarMap d s) (approximation d s)) p=
      correctionValue (collar d s) p := by
  have he := approximation_low d s hv (collarMap d s p) (by simpa [collarMap_height] using hp)
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  change (approximation d s).1 (collarMap d s p)=(physicalCollar d s).1 (collarMap d s p) at ha
  change (approximation d s).2 (collarMap d s p)=(physicalCollar d s).2 (collarMap d s p) at hb
  calc
    _ = correctionValue (correctionPullback (collarMap d s) (physicalCollar d s)) p := by
      apply Prod.ext <;> ext i k <;>
        simp only [correctionValue,correctionPullback,oneFormPullback,ha,hb]
    _ = _ := physical_collar_pullback d s hg p

end KWTargetBentBoundaryPullback
