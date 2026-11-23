import PackagedScalarImport
import ActualOperatorConjugation

/-! Actual A1 operator on total fields. Output transport is the six-two-form
and two-scalar map, with the actual inverse alignment on correction one-forms.
No boundedness, completed operator, or inverse is asserted in this module. -/
noncomputable section
namespace KWA1Operator
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWStaticKWAlgebra KWAlignedAugmentedSource KWOperatorConjugation
open KWStaticKWReconstruction (derivatives)
open KWStaticKWDerivatives (slice)

/-- All eight physical linearized rows, including the original positive
component affine gauge, evaluated with actual coordinate derivatives. -/
def physicalLinear (background v:Correction) : Output := fun p=>
  let A:=background.1 p
  let P:=background.2 p
  let a:=v.1 p
  let b:=v.2 p
  let da:=derivatives v.1 p
  let db:=derivatives v.2 p
  ![linearQ A P a b da db 0 1,linearQ A P a b da db 0 2,
    linearQ A P a b da db 0 3,linearQ A P a b da db 1 2,
    linearQ A P a b da db 1 3,linearQ A P a b da db 2 3,
    linearG A P a b db,gaugeS A P a b da]

def inverseCorrection (d:Data) (s:Amplitude) (u:Correction) : Correction :=
  correctionPullback (Function.invFun (alignment d s)) u

def alignedLinear (d:Data) (s:Amplitude) (u:Correction) : Output :=
  coordinatePullback (alignment d s)
    (physicalLinear (approximation d s) (inverseCorrection d s u))

def staticLinear (d:Data) : Correction→Output := physicalLinear (staticBackground d)

def alignedNonlinear (d:Data) (s:Amplitude) (u:Correction) : Output :=
  coordinatePullback (alignment d s)
    (augmentedSource (approximation d s) (inverseCorrection d s u))

/-- The independent gauge row of the linear operator is precisely the
minimum target's physical affine gauge. -/
theorem physical_gauge (background v:Correction) (p:Point) :
    physicalLinear background v p 7=gaugeRow background v p := rfl

/-- No formal inverse-map hypothesis is used at zero amplitude: the actual
alignment is the identity and the actual background is the static pair. -/
theorem aligned_zero_amplitude (d:Data) (u:Correction) :
    alignedLinear d 0 u=staticLinear d u := by
  have hi:Function.invFun (id:Point→Point)=id:=by
    funext p
    exact Function.leftInverse_invFun Function.injective_id p
  simp only [alignedLinear,inverseCorrection,alignment_zero,hi,
    correctionPullback_id,coordinate_pullback_id,approximation_zero,staticLinear]

private theorem actual_slice_differentiable (A:KWTargetPerturbation.Field) (p:Point)
    (h:DifferentiableAt ℝ A p) (axis i:Fin 4) (k:Fin 3) :
    DifferentiableAt ℝ (slice (fun q=>A q i k) p axis) (p axis) := by
  have hc: DifferentiableAt ℝ (fun q=>A q i k) p:= differentiableAt_pi.mp (differentiableAt_pi.mp h i) k
  have hu:DifferentiableAt ℝ (fun q=>A q i k) (Function.update p axis (p axis)):=by simpa using hc
  exact hu.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt

/-- Actual affine first variation in the six two-form rows. This is about
ordinary affine corrections, not an exponential gauge action. -/
theorem physical_first_variation_Q (background v:Correction) (p:Point)
    (hA:DifferentiableAt ℝ background.1 p) (hP:DifferentiableAt ℝ background.2 p)
    (ha:DifferentiableAt ℝ v.1 p) (hb:DifferentiableAt ℝ v.2 p)
    (r:Fin 6) (k:Fin 3) :
    HasDerivAt (fun t:ℝ=>augmentedSource background (t • v) p r.castSucc.castSucc k)
      (physicalLinear background v p r.castSucc.castSucc k) 0 := by
  have hh:=KWActualOperatorConjugation.first_variation_Q background.1 background.2 v.1 v.2 p
    (actual_slice_differentiable _ p hA) (actual_slice_differentiable _ p hP)
    (actual_slice_differentiable _ p ha) (actual_slice_differentiable _ p hb)
    (pairFirst r) (pairSecond r) k
  fin_cases r <;> exact hh

/-- The seventh physical row is negative codivergence and has its own
first variation; it is not identified with the affine gauge row. -/
theorem physical_first_variation_G (background v:Correction) (p:Point)
    (hP:DifferentiableAt ℝ background.2 p) (hb:DifferentiableAt ℝ v.2 p) (k:Fin 3) :
    HasDerivAt (fun t:ℝ=>augmentedSource background (t • v) p 6 k)
      (physicalLinear background v p 6 k) 0 := by
  exact KWActualOperatorConjugation.first_variation_G background.1 background.2 v.1 v.2 p
    (actual_slice_differentiable _ p hP) (actual_slice_differentiable _ p hb) k

/-- The eighth row is genuinely linear in the correction, with zero forcing
and zero quadratic term, and retains the positive component gauge sign. -/
theorem physical_first_variation_S (background v:Correction) (p:Point)
    (ha:DifferentiableAt ℝ v.1 p) (k:Fin 3) :
    HasDerivAt (fun t:ℝ=>augmentedSource background (t • v) p 7 k)
      (physicalLinear background v p 7 k) 0 := by
  have hd (t:ℝ):derivatives (t • v.1) p=t • derivatives v.1 p := by
    funext axis i k
    exact ((actual_slice_differentiable _ p ha axis i k).hasDerivAt.const_mul t).deriv
  have he (t:ℝ):augmentedSource background (t • v) p 7 k=
      t*physicalLinear background v p 7 k := by
    change gaugeS (background.1 p) (background.2 p) (t • v.1 p) (t • v.2 p)
      (derivatives (t • v.1) p) k=t*gaugeS (background.1 p) (background.2 p)
        (v.1 p) (v.2 p) (derivatives v.1 p) k
    rw [hd]
    fin_cases k <;> simp [gaugeS,cov,bracket,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      Matrix.vecHead,Matrix.vecTail] <;> ring
  simp_rw [he]
  simpa using (hasDerivAt_id (0:ℝ)).mul_const (physicalLinear background v p 7 k)

/-- All twenty-four scalar output components are actual affine directional
first variations. No interchange of mixed derivatives is assumed. -/
theorem physical_first_variation (background v:Correction) (p:Point)
    (hA:DifferentiableAt ℝ background.1 p) (hP:DifferentiableAt ℝ background.2 p)
    (ha:DifferentiableAt ℝ v.1 p) (hb:DifferentiableAt ℝ v.2 p) :
    HasDerivAt (fun t:ℝ=>augmentedSource background (t • v) p)
      (physicalLinear background v p) 0 := by
  apply hasDerivAt_pi.mpr
  intro r
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases r
  · exact physical_first_variation_Q background v p hA hP ha hb 0 k
  · exact physical_first_variation_Q background v p hA hP ha hb 1 k
  · exact physical_first_variation_Q background v p hA hP ha hb 2 k
  · exact physical_first_variation_Q background v p hA hP ha hb 3 k
  · exact physical_first_variation_Q background v p hA hP ha hb 4 k
  · exact physical_first_variation_Q background v p hA hP ha hb 5 k
  · exact physical_first_variation_G background v p hP hb k
  · exact physical_first_variation_S background v p ha k

private theorem inverseCorrection_smul (d:Data) (s:Amplitude) (u:Correction) (t:ℝ) :
    inverseCorrection d s (t • u)=t • inverseCorrection d s u := by
  apply Prod.ext <;> ext p i k <;>
    simp [inverseCorrection,correctionPullback,oneFormPullback,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_assoc,mul_left_comm]

private theorem pullback_first_variation (J:Matrix (Fin 4) (Fin 4) ℝ)
    (f:ℝ→Value) (v:Value) (h:HasDerivAt f v 0) :
    HasDerivAt (fun t=>pullbackValue J (f t)) (pullbackValue J v) 0 := by
  have hr (a:Fin 8):HasDerivAt (fun t=>f t a) (v a) 0:=hasDerivAt_pi.mp h a
  have ht (r:Fin 6):HasDerivAt
      (fun t=>∑a:Fin 6,minor J (pairFirst r) (pairSecond r) (pairFirst a) (pairSecond a) • f t a.castSucc.castSucc)
      (∑a:Fin 6,minor J (pairFirst r) (pairSecond r) (pairFirst a) (pairSecond a) • v a.castSucc.castSucc) 0 := by
    apply HasDerivAt.sum
    intro a _
    exact (hr a.castSucc.castSucc).const_smul _
  apply hasDerivAt_pi.mpr
  intro r
  fin_cases r
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact ht 3
  · exact ht 4
  · exact ht 5
  · exact hr 6
  · exact hr 7

/-- The declared aligned operator is the actual affine first variation of
the transported nonlinear equation. The hypotheses are ordinary local C1
regularity of the physical background and pushed correction, not derivative
arrays, a source bound, or an operator estimate. -/
theorem aligned_first_variation (d:Data) (s:Amplitude) (u:Correction) (p:Point)
    (hA:DifferentiableAt ℝ (approximation d s).1 (alignment d s p))
    (hP:DifferentiableAt ℝ (approximation d s).2 (alignment d s p))
    (ha:DifferentiableAt ℝ (inverseCorrection d s u).1 (alignment d s p))
    (hb:DifferentiableAt ℝ (inverseCorrection d s u).2 (alignment d s p)) :
    HasDerivAt (fun t:ℝ=>alignedNonlinear d s (t • u) p) (alignedLinear d s u p) 0 := by
  have h:=physical_first_variation (approximation d s) (inverseCorrection d s u)
    (alignment d s p) hA hP ha hb
  have he:=pullback_first_variation (jacobian (alignment d s) p) _ _ h
  simpa only [alignedNonlinear,alignedLinear,coordinatePullback,inverseCorrection_smul] using he

/-- The actual inverse Jacobian is necessary: pulling the physical correction
back by the alignment recovers every reference correction exactly. -/
theorem inverse_correction_roundtrip (d:Data) (s:Amplitude) (hg:ValidGeometry d s)
    (u:Correction) : alignedCorrection d s (inverseCorrection d s u)=u := by
  rcases hg with ⟨_,ha,_,_,hs,hi,_⟩
  apply Prod.ext <;> funext p
  · exact KWTargetBentBoundaryPullback.inverse_pullback (alignment d s) u.1 p ha
      ((hs.differentiable (WithTop.coe_le_coe.mpr le_top)) p)
      ((hi.differentiable (WithTop.coe_le_coe.mpr le_top)) (alignment d s p))
  · exact KWTargetBentBoundaryPullback.inverse_pullback (alignment d s) u.2 p ha
      ((hs.differentiable (WithTop.coe_le_coe.mpr le_top)) p)
      ((hi.differentiable (WithTop.coe_le_coe.mpr le_top)) (alignment d s p))

end KWA1Operator