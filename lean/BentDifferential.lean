import SmallBendCoordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual derivative invertibility. The full maps are treated as triangular
height-preserving maps; no bound on the alignment height cross term is assumed. -/
noncomputable section
namespace KWTargetBentDifferential
open KWTargetPerturbation KWTargetApproximation KWTargetBentInverse
open scoped ContDiff

private theorem psi_differentiable (d : Data) (hd : ValidData d) (s : Amplitude) :
    Differentiable ℝ (psi d s) :=
  ((KWTargetBentSmoothness.joint_psi_smooth d hd).comp
    (contDiff_const.prodMk contDiff_id)).differentiable (WithTop.coe_le_coe.mpr le_top)

theorem boundary_derivative_injective (d : Data) (hd : ValidData d) (s : Amplitude)
    (hl : LipschitzWith (1/2) (displacement d s)) (q : BoundaryPoint) :
    Function.Injective (fderiv ℝ (psi d s) q) := by
  let A := fderiv ℝ (displacement d s) q
  have hn : ‖A‖≤(1/2:ℝ) := by
    simpa [A] using norm_fderiv_le_of_lipschitz ℝ hl
  have hdiff := (psi_differentiable d hd s q).hasFDerivAt.sub (hasFDerivAt_id q)
  have he : A = fderiv ℝ (psi d s) q-ContinuousLinearMap.id ℝ BoundaryPoint := hdiff.fderiv
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (psi d s) q).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change (fderiv ℝ (psi d s) q) v=0 at hv
  have hAv : A v = -v := by simp [he,hv]
  have hb := A.le_opNorm v
  rw [hAv,norm_neg] at hb
  have hmul := mul_le_mul_of_nonneg_right hn (norm_nonneg v)
  have hz : ‖v‖=0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hz

private theorem line_derivative (p v : Point) :
    HasDerivAt (fun t:ℝ=>p+t • v) v 0 := by
  simpa using (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const v)

private theorem triangular_injective (F : Point → Point)
    (g : ℝ → BoundaryPoint → BoundaryPoint) (p : Point)
    (hF : DifferentiableAt ℝ F p)
    (hform : ∀ p, F p=extendPoint (g (p 3) (boundaryPoint p)) (p 3))
    (hg : DifferentiableAt ℝ (g (p 3)) (boundaryPoint p))
    (hgi : Function.Injective (fderiv ℝ (g (p 3)) (boundaryPoint p))) :
    Function.Injective (fderiv ℝ F p) := by
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ F p).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change (fderiv ℝ F p) v=0 at hv
  have hpath := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (line_derivative p v) (by simp)
  simp only [Function.comp_def] at hpath
  have hheight := hasDerivAt_pi.mp hpath 3
  have hheq : (fun t:ℝ=>F (p+t • v) 3) = (fun t:ℝ=>p 3+t*v 3) := by
    funext t
    rw [hform]
    rfl
  rw [hheq,hv] at hheight
  have hheight' := (hasDerivAt_const (0:ℝ) (p 3)).add ((hasDerivAt_id (0:ℝ)).mul_const (v 3))
  have hv3 : v 3=0 := by simpa using hheight'.unique hheight
  have hbpath : HasDerivAt (fun t:ℝ=>boundaryPoint (p+t • v)) (boundaryPoint v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;>
      simpa [boundaryPoint] using (hasDerivAt_pi.mp (line_derivative p v) _)
  have hgpath := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hbpath (by simp)
  simp only [Function.comp_def] at hgpath
  have hgzero : (fderiv ℝ (g (p 3)) (boundaryPoint p)) (boundaryPoint v)=0 := by
    ext i
    have hi := hasDerivAt_pi.mp hgpath i
    have hj := hasDerivAt_pi.mp hpath i.castSucc
    have he : (fun t:ℝ=>F (p+t • v) i.castSucc) =
        (fun t:ℝ=>g (p 3) (boundaryPoint (p+t • v)) i) := by
      funext t
      rw [hform]
      have hh : (p+t • v) 3=p 3 := by simp [Pi.smul_apply,hv3]
      rw [hh]
      fin_cases i <;> rfl
    rw [he,hv] at hj
    exact hi.unique hj
  have hzb : boundaryPoint v=0 := hgi (by simpa using hgzero)
  ext i
  fin_cases i
  · exact congrFun hzb 0
  · exact congrFun hzb 1
  · exact congrFun hzb 2
  · exact hv3

private theorem iso_of_injective (F : Point → Point) (p : Point)
    (hd : DifferentiableAt ℝ F p) (hi : Function.Injective (fderiv ℝ F p)) :
    ∃ e : Point ≃L[ℝ] Point, HasFDerivAt F e.toContinuousLinearMap p := by
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F p).toLinearMap hi).toContinuousLinearEquiv
  refine ⟨e,?_⟩
  exact hd.hasFDerivAt

theorem collar_differential (d : Data) (hd : ValidData d) (s : Amplitude)
    (hl : LipschitzWith (1/2) (displacement d s)) (p : Point) :
    ∃ e : Point ≃L[ℝ] Point, HasFDerivAt (collarMap d s) e.toContinuousLinearMap p := by
  have hf := (KWTargetBentSmoothness.collar_smooth d hd s).differentiable
    (WithTop.coe_le_coe.mpr le_top)
  apply iso_of_injective _ p (hf p)
  exact triangular_injective (collarMap d s) (fun _=>psi d s) p (hf p)
    (fun _=>rfl) (psi_differentiable d hd s _)
    (boundary_derivative_injective d hd s hl _)

theorem alignment_differential (d : Data) (hd : ValidData d) (s : Amplitude)
    (hl : ∀ y:ℝ, LipschitzWith (1/2) (displacement d ((d.heightCutoff y) • s))) (p : Point) :
    ∃ e : Point ≃L[ℝ] Point, HasFDerivAt (alignment d s) e.toContinuousLinearMap p := by
  have hf := (KWTargetBentSmoothness.alignment_smooth d hd s).differentiable
    (WithTop.coe_le_coe.mpr le_top)
  apply iso_of_injective _ p (hf p)
  exact triangular_injective (alignment d s) (fun y=>psi d ((d.heightCutoff y) • s)) p (hf p)
    (fun _=>rfl) (psi_differentiable d hd _ _)
    (boundary_derivative_injective d hd _ (hl (p 3)) _)

theorem small_differentials (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, KWMinimumTarget.amplitudeSize s<rho →
      (∀ p : Point, ∃ e : Point ≃L[ℝ] Point, HasFDerivAt (collarMap d s) e.toContinuousLinearMap p) ∧
      (∀ p : Point, ∃ e : Point ≃L[ℝ] Point, HasFDerivAt (alignment d s) e.toContinuousLinearMap p) := by
  obtain ⟨rho,hrho,hsmall⟩ := KWTargetSmallBendCoordinates.small_displacements d hd
  exact ⟨rho,hrho,fun s hs=>⟨collar_differential d hd s (hsmall s hs).1,
    alignment_differential d hd s (hsmall s hs).2⟩⟩

end KWTargetBentDifferential
