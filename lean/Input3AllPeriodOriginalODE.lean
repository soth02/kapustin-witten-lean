import Input3AllPeriodModalReadout

open Set KWTargetPerturbation KWFmu370 KWMW268 KWGraph545 GmOffDiagSym159
open MWLitLprimePhysicalLinearMap772
open MWLitSpModeOdeIffLphysSlabLean805 (transpose_mul_M3)
open Input3ModeCommutation (slot)
open Input3OriginalProjectors (band)
open scoped BigOperators Matrix
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

private theorem rational_mul (B C : Matrix (Fin 24) (Fin 24) ℚ) : cR (B*C) = cR B*cR C := by
  change (Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix (B*C) = _
  exact map_mul _ _ _

private theorem normal_inversion : cR (KWXprimeU0.M 3).transpose * cR (KWXprimeU0.M 3) = 1 := by
  rw [← rational_mul,transpose_mul_M3]
  exact (Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix.map_one

private theorem normal_zero : cR (KWXprimeU0.M 3).transpose * cR KWXprimeU0.B1 = -Ac := by
  rw [← rational_mul]
  change _ = -cR (-(KWXprimeU0.M 3).transpose * KWXprimeU0.B1)
  rw [Matrix.neg_mul]
  change _ = -(Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix (-_)
  rw [map_neg,neg_neg]
  rfl

/-- Arbitrary-period modal equation of any original Cartesian state.
The transformed forcing retains the literal transposed normal matrix. -/
theorem original_ode (k : ℕ) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    (hp : PeriodicInterior k U) {s : ℝ} (hs : s ∈ band) (n : Label) :
    HasDerivAt (fun t => profile k U t n)
      ((Input3AllPeriod.generator k n s).mulVec (profile k U s n) +
        (cR (KWXprimeU0.M 3).transpose).mulVec (profile k (lphysSlab U) s n)) s := by
  apply (profile_height k U hU hs n).congr_deriv
  let W := profile k U s n
  let V := profile k (slot U 3) s n
  let F := profile k (lphysSlab U) s n
  let T := cR (KWXprimeU0.M 3).transpose
  have tang (j : Fin 3) : T.mulVec ((cR (KWXprimeU0.M j.castSucc)).mulVec (profile k (slot U j.castSucc) s n)) =
      (Complex.I*(Input3AllPeriod.frequency k n j:ℂ)) • (Jc j).mulVec W := by
    rw [Matrix.mulVec_mulVec,profile_tangent k U hU hp hs n j,Matrix.mulVec_smul]
    rw [Jc,rational_mul]
  have norm : T.mulVec ((cR (KWXprimeU0.M 3)).mulVec V) = V := by
    rw [Matrix.mulVec_mulVec,show T * cR (KWXprimeU0.M 3) = 1 from normal_inversion,Matrix.one_mulVec]
  have zero : T.mulVec ((cR KWXprimeU0.B1).mulVec W) = -(Ac.mulVec W) := by
    rw [Matrix.mulVec_mulVec,show T * cR KWXprimeU0.B1 = -Ac from normal_zero,Matrix.neg_mulVec]
  have e := congrArg T.mulVec (profile_physical k U hU hs n)
  change T.mulVec F = _ at e
  rw [Fin.sum_univ_castSucc] at e
  simp only [Fin.sum_univ_three,Matrix.mulVec_add,Matrix.mulVec_smul] at e
  change T.mulVec F = (_+_+_) + T.mulVec ((cR (KWXprimeU0.M 3)).mulVec V) +
    ((s⁻¹:ℝ):ℂ) • T.mulVec ((cR KWXprimeU0.B1).mulVec W) at e
  rw [tang 0,tang 1,tang 2,norm,zero] at e
  change V = (Input3AllPeriod.generator k n s).mulVec W + T.mulVec F
  rw [e]
  simp only [Input3AllPeriod.generator,Input3AllPeriod.symbol,Fin.sum_univ_three,Matrix.add_mulVec,
    Matrix.smul_mulVec_assoc,Matrix.neg_mulVec,smul_add,smul_smul,neg_mul,neg_smul,smul_neg]
  abel

theorem homogeneous_ode (k : ℕ) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    (hp : PeriodicInterior k U) (hzero : EqOn (lphysSlab U) 0 (Q0box k))
    {s : ℝ} (hs : s ∈ band) (n : Label) :
    HasDerivAt (fun t => profile k U t n) ((Input3AllPeriod.generator k n s).mulVec (profile k U s n)) s := by
  have he : profile k (lphysSlab U) s n = 0 := by
    funext l
    change chartCoefficient k _ s l (-n) = 0
    rw [chart_coefficient_congr hzero hs]
    simp [chartCoefficient,coefficient]
  simpa only [he,Matrix.mulVec_zero,add_zero] using original_ode k U hU hp hs n

end Input3AllPeriodSeparation
