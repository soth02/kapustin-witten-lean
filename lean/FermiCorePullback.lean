import FermiCoreFields
import FermiSourceTransport
import BentBoundaryPullback
noncomputable section
namespace KWTargetFermiCorePullback
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry KWTargetFermiCoreFields
open scoped ContDiff

private theorem collar_direction (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p v : Point) :
    fderiv ℝ (collarMap d s) p v =
      extendPoint (fderiv ℝ (psi d s) (boundaryPoint p) (boundaryPoint v)) (v 3) := by
  have hl : HasDerivAt (fun t:ℝ=>p+t • v) v 0 := by
    simpa using (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const v)
  have hb : HasDerivAt (fun t:ℝ=>boundaryPoint (p+t • v)) (boundaryPoint v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i <;> simpa [boundaryPoint] using hasDerivAt_pi.mp hl _
  have hpsi : DifferentiableAt ℝ (psi d s) (boundaryPoint p) :=
    ((KWTargetBentSmoothness.joint_psi_smooth d hd).comp
      ((contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : BoundaryPoint => s)).prodMk contDiff_id)).differentiable
        (WithTop.coe_le_coe.mpr le_top) _
  have hc := hpsi.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hb (by simp)
  have hf := (hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  ext k; fin_cases k
  · exact (hasDerivAt_pi.mp hf 0).unique (by simpa [collarMap,extendPoint,Function.comp_def] using hasDerivAt_pi.mp hc 0)
  · exact (hasDerivAt_pi.mp hf 1).unique (by simpa [collarMap,extendPoint,Function.comp_def] using hasDerivAt_pi.mp hc 1)
  · exact (hasDerivAt_pi.mp hf 2).unique (by simpa [collarMap,extendPoint,Function.comp_def] using hasDerivAt_pi.mp hc 2)
  · exact (hasDerivAt_pi.mp hf 3).unique (by simpa [collarMap,extendPoint,Function.comp_def] using hasDerivAt_pi.mp hl 3)

theorem collar_columns (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) :
    (fun i => fderiv ℝ (collarMap d s) p (coordinateVector i)) =
      ![(1-curvature d s j (p 0)*p 2) • ![1,0,slope d s j (p 0),0],
        coordinateVector 1, extendPoint (normal d s j (p 0)) 0,coordinateVector 3] := by
  obtain ⟨h0,h1,h2⟩ := KWTargetFermiCoreFrame.columns d hd s j (boundaryPoint p) hp
  ext i k
  fin_cases i <;> rw [collar_direction d hd s hg] <;> dsimp only
  · change extendPoint (fderiv ℝ (psi d s) (boundaryPoint p) (boundaryPoint (coordinateVector (0 : Fin 4)))) (coordinateVector (0 : Fin 4) 3) k = _
    have he : boundaryPoint (coordinateVector 0)=basis 0 := by ext l; fin_cases l <;> rfl
    rw [he]
    change extendPoint (column d s (boundaryPoint p) 0) _ k=_
    rw [h0]; fin_cases k <;> simp [extendPoint,coordinateVector,boundaryPoint,Pi.smul_apply]
  · change extendPoint (fderiv ℝ (psi d s) (boundaryPoint p) (boundaryPoint (coordinateVector (1 : Fin 4)))) (coordinateVector (1 : Fin 4) 3) k = _
    have he : boundaryPoint (coordinateVector 1)=basis 1 := by ext l; fin_cases l <;> rfl
    rw [he]
    change extendPoint (column d s (boundaryPoint p) 1) _ k=_
    rw [h1]; fin_cases k <;> rfl
  · change extendPoint (fderiv ℝ (psi d s) (boundaryPoint p) (boundaryPoint (coordinateVector (2 : Fin 4)))) (coordinateVector (2 : Fin 4) 3) k = _
    have he : boundaryPoint (coordinateVector 2)=basis 2 := by ext l; fin_cases l <;> rfl
    rw [he]
    change extendPoint (column d s (boundaryPoint p) 2) _ k=_
    rw [h2]; rfl
  · change extendPoint (fderiv ℝ (psi d s) (boundaryPoint p) (boundaryPoint (coordinateVector (3 : Fin 4)))) (coordinateVector (3 : Fin 4) 3) k = _
    have he : boundaryPoint (coordinateVector 3)=0 := by ext l; fin_cases l <;> rfl
    rw [he]
    change extendPoint (fderiv ℝ (psi d s) (boundaryPoint p) 0) 1 k=_
    rw [map_zero]; fin_cases k <;> rfl


def rescaleTime (H : ℝ) (A : KWStaticKWAlgebra.Fields) : KWStaticKWAlgebra.Fields :=
  fun i => (if i=0 then H⁻¹ else 1) • A i

set_option maxHeartbeats 0 in
theorem inverse_coefficients (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j)
    (A : KWStaticKWReconstruction.Field) :
    oneFormPullback (Function.invFun (collarMap d s)) A (collarMap d s p)=
      KWTargetFermiSourceTransport.rotateField (alpha d s j (p 0))⁻¹
        (slope d s j (p 0)/alpha d s j (p 0))
        (rescaleTime (tangentFactor d s j (boundaryPoint p)) (A p)) := by
  have h := KWTargetBentBoundaryPullback.inverse_pullback (collarMap d s) A p hg.1
    (hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p)
    (hg.2.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) _)
  rw [←h]
  generalize oneFormPullback (Function.invFun (collarMap d s)) A = B
  have hcols := collar_columns d hd s hg j p hp
  have hcol (i : Fin 4) := congrFun hcols i
  have ha : alpha d s j (p 0)≠0 := by unfold alpha; positivity
  have hs : (alpha d s j (p 0))^2=1+(slope d s j (p 0))^2 :=
    Real.sq_sqrt (by positivity)
  have hk : 1-curvature d s j (p 0)*p 2≠0 := by
    have hh := (hg.2.2.2.2.2.2 (boundaryPoint p)).1
    rw [KWTargetFermiCoreFrame.core_determinant d hd s j (boundaryPoint p) hp] at hh
    intro hz; simp [tangentFactor,boundaryPoint,hz] at hh
  dsimp only [KWTargetFermiCoreGeometry.slope] at hs
  ext i k; fin_cases i <;>
    simp [KWTargetFermiSourceTransport.rotateField,rescaleTime,Pi.smul_apply]
  all_goals simp only [oneFormPullback,hcol,Fin.sum_univ_four]
  all_goals simp [extendPoint,normal,coordinateVector,Pi.single_apply,tangentFactor,boundaryPoint,Pi.smul_apply,KWTargetFermiCoreGeometry.slope]
  · field_simp [ha,hk]
    linear_combination B (collarMap d s p) 0 k * (alpha d s j (p 0))^3 * (1-curvature d s j (p 0)*p 2) * hs
  · field_simp [ha,hk]
    linear_combination B (collarMap d s p) 2 k * (alpha d s j (p 0))^3 * (1-curvature d s j (p 0)*p 2) * hs

theorem physical_fields (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) :
    (physicalCollar d s).1 (collarMap d s p)=
      KWTargetFermiSourceTransport.rotateField (alpha d s j (p 0))⁻¹
        (slope d s j (p 0)/alpha d s j (p 0)) (coreConnection d s j p) ∧
    (physicalCollar d s).2 (collarMap d s p)=
      KWTargetFermiSourceTransport.rotateField (alpha d s j (p 0))⁻¹
        (slope d s j (p 0)/alpha d s j (p 0)) ((staticBackground d).2 p) := by
  obtain ⟨hA,hPhi⟩ := fields_on_core d hd s hg j p hp
  constructor
  · change oneFormPullback (Function.invFun (collarMap d s)) (collar d s).1 (collarMap d s p)=_
    rw [inverse_coefficients d hd s hg j p hp]
    exact congrArg _ hA
  · change oneFormPullback (Function.invFun (collarMap d s)) (collar d s).2 (collarMap d s p)=_
    rw [inverse_coefficients d hd s hg j p hp]
    exact congrArg _ hPhi

theorem approximation_fields (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j)
    (hy : p 3≤d.Y) :
    correctionValue (approximation d s) (collarMap d s p)=
      (KWTargetFermiSourceTransport.rotateField (alpha d s j (p 0))⁻¹
        (slope d s j (p 0)/alpha d s j (p 0)) (coreConnection d s j p),
       KWTargetFermiSourceTransport.rotateField (alpha d s j (p 0))⁻¹
        (slope d s j (p 0)/alpha d s j (p 0)) ((staticBackground d).2 p)) := by
  rw [KWTargetBentBoundaryPullback.approximation_low d s hd (collarMap d s p)
    (by simpa [collarMap,extendPoint] using hy)]
  obtain ⟨hA,hPhi⟩ := physical_fields d hd s hg j p hp
  exact Prod.ext hA hPhi

end KWTargetFermiCorePullback

