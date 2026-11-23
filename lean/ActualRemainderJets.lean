import OrdinaryCollarDecomposition
import OrdinaryFrameFields
import FermiProfileTangential
import FermiScalarJets
noncomputable section
namespace KWActualRemainderJets
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryTrace KWTargetOrdinaryBound KWTargetScalarResidualInput
open KWStaticKWReconstruction KWStaticKWAlgebra
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice timeSpatial coordDeriv_eq)
open Set Filter
open scoped Topology ContDiff

def scalarRemainder (d : Data) (p : Point) : ℝ :=
  U d p-(Real.log (p 3)+ordinaryScalarReference d (boundaryPoint p))

private theorem reference_square_positive (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    0<((p 1)^2-(p 2)^2-d.a^2)^2+(2*p 1*p 2)^2 := by
  change 0<Real.sqrt _ at ho
  rw [Real.sqrt_pos] at ho
  convert ho using 1
  simp [Pr,Pi,roots,KWScalarCoordinateBridge.polyRe,KWScalarCoordinateBridge.polyIm,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,extendPoint,boundaryPoint]
  ring

private theorem reference_gradient_smooth (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (j : Fin 2) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Point=>referenceTangential d (boundaryPoint q) j) p := by
  have hx : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point=>q 1) := contDiff_apply ℝ ℝ 1
  have hw : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point=>q 2) := contDiff_apply ℝ ℝ 2
  have hr:=((hx.pow 2).sub (hw.pow 2)).sub (contDiff_const (c:=d.a^2))
  have hb:=((contDiff_const (c:=(2:ℝ))).mul hx).mul hw
  have hd:=ne_of_gt (reference_square_positive d p ho)
  fin_cases j
  · exact ((hr.mul ((contDiff_const (c:=(2:ℝ))).mul hx)).add
      (hb.mul ((contDiff_const (c:=(2:ℝ))).mul hw))).contDiffAt.div
        ((hr.pow 2).add (hb.pow 2)).contDiffAt hd
  · exact ((hr.mul ((contDiff_const (c:=(-2:ℝ))).mul hw)).add
      (hb.mul ((contDiff_const (c:=(2:ℝ))).mul hx))).contDiffAt.div
        ((hr.pow 2).add (hb.pow 2)).contDiffAt hd

private theorem has_coord_self {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (axis : Fin 4) :
    HasCoordDeriv f p axis (coordDeriv f p axis) := by
  have hfu : DifferentiableAt ℝ f (Function.update p axis (p axis)) := by simpa using hf
  exact (hfu.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt).hasDerivAt

/-- Actual canonical scalar errors have genuine local regularity; the
reference denominator is certified from the ordinary-root exclusion. -/
theorem gradient_error_smooth (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) (j : Fin 3) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q=>gradientError d q j) p := by
  have hg:=KWTargetJointApproximation.gradient_smooth_at d hs p hp j
  fin_cases j
  · exact hg.sub (reference_gradient_smooth d p ho 0)
  · exact hg.sub (reference_gradient_smooth d p ho 1)
  · exact hg.sub (contDiffAt_const.div (contDiff_apply ℝ ℝ 3).contDiffAt (ne_of_gt hp))

/-- The given Hessian error is the actual derivative of the actual gradient
error. No Hessian array is supplied. -/
theorem gradient_error_jets (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) (i j : Fin 3) :
    HasCoordDeriv (fun q=>gradientError d q i) p j.succ (hessianError d p i j) :=
  has_coord_self ((gradient_error_smooth d hs p hp ho i).differentiableAt (by norm_num)) j.succ

theorem scalar_remainder_eq (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    scalarRemainder d p=ordinaryRemainder d (boundaryPoint p) (p 3) := by
  have he : extendPoint (boundaryPoint p) (p 3)=p := by ext i; fin_cases i <;> rfl
  simp only [scalarRemainder,ordinaryScalarReference,ordinaryRemainder,he]
  rw [Real.log_mul (ne_of_gt hp) (ne_of_gt ho)]

private theorem log_reference_spatial (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (j : Fin 2) :
    HasCoordDeriv (fun q=>ordinaryScalarReference d (boundaryPoint q)) p j.succ.castSucc
      (referenceTangential d (boundaryPoint p) j) := by
  have hh:=reference_is_log_derivative d (boundaryPoint p) ho j
  have ht : HasDerivAt (fun t:ℝ=>t-p j.succ.castSucc) 1 (p j.succ.castSucc) :=
    (hasDerivAt_id _).sub_const _
  have hh' : HasDerivAt (fun t:ℝ=>ordinaryScalarReference d
      (boundaryPoint p+(t-p j.succ.castSucc) • basis j.succ))
      (referenceTangential d (boundaryPoint p) j) (p j.succ.castSucc) := by
    have hh0 : HasDerivAt (fun t:ℝ=>ordinaryScalarReference d (boundaryPoint p+t • basis j.succ))
        (referenceTangential d (boundaryPoint p) j) (p j.succ.castSucc-p j.succ.castSucc) := by simpa using hh
    simpa using hh0.comp (h:=fun t:ℝ=>t-p j.succ.castSucc) (p j.succ.castSucc) ht
  unfold HasCoordDeriv
  convert hh' using 1
  funext t
  apply congrArg (ordinaryScalarReference d)
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [slice,boundaryPoint,basis,Pi.single_apply,Function.update]

private theorem log_reference_jets (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) :
    HasCoordDeriv (fun q=>ordinaryScalarReference d (boundaryPoint q)) p axis
      (![0,referenceTangential d (boundaryPoint p) 0,referenceTangential d (boundaryPoint p) 1,0] axis) := by
  unfold HasCoordDeriv
  fin_cases axis
  · convert hasDerivAt_const (p 0) (ordinaryScalarReference d (boundaryPoint p)) using 1
  · exact log_reference_spatial d p ho 0
  · exact log_reference_spatial d p ho 1
  · convert hasDerivAt_const (p 3) (ordinaryScalarReference d (boundaryPoint p)) using 1

/-- The split-log remainder has exactly the canonical gradient error;
there is no time component and no assumed reference derivative array. -/
theorem scalar_remainder_jets (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) :
    HasCoordDeriv (scalarRemainder d) p axis (timeSpatial (gradientError d p) axis) := by
  have hu:=(KWTargetFermiScalarJets.canonical_static_jet d hs p hp).scalar axis
  have hb:=log_reference_jets d p ho axis
  have hy : HasCoordDeriv (fun q : Point=>Real.log (q 3)) p axis
      (if axis=3 then 1/p 3 else 0) := by
    unfold HasCoordDeriv
    fin_cases axis
    · simpa [slice] using hasDerivAt_const (p 0) (Real.log (p 3))
    · simpa [slice] using hasDerivAt_const (p 1) (Real.log (p 3))
    · simpa [slice] using hasDerivAt_const (p 2) (Real.log (p 3))
    · simpa [slice] using (Real.hasDerivAt_log (ne_of_gt hp))
  have hh:=hu.sub (hy.add hb)
  unfold HasCoordDeriv
  convert hh using 1
  fin_cases axis <;> simp [timeSpatial,gradientError]

private theorem error_time (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈halfSpace) (i : Fin 3) :
    HasCoordDeriv (fun q=>gradientError d q i) p 0 0 := by
  have hg:=(KWTargetFermiScalarJets.canonical_static_jet d hs p hp).gradient 0 i
  have h0 : HasCoordDeriv (gradient (U d) i) p 0 0 := hg
  let R : Fin 3→ℝ := ![referenceTangential d (boundaryPoint p) 0,
    referenceTangential d (boundaryPoint p) 1,1/p 3]
  have he : slice (fun q=>gradientError d q i) p 0=
      fun t=>slice (gradient (U d) i) p 0 t-R i := by
    funext t
    fin_cases i <;> simp [slice,gradientError,R,referenceTangential,boundaryPoint]
  unfold HasCoordDeriv
  rw [he]
  simpa using h0.sub_const (R i)
theorem gradient_error_all_jets (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) (i : Fin 3) :
    HasCoordDeriv (fun q=>gradientError d q i) p axis (timeSpatial (hessianError d p i) axis) := by
  fin_cases axis
  · exact error_time d hs p hp i
  · exact gradient_error_jets d hs p hp ho i 0
  · exact gradient_error_jets d hs p hp ho i 1
  · exact gradient_error_jets d hs p hp ho i 2

/-- The actual amplitude-independent Higgs remainder in the orthonormal
frame. Its exponential contains the actual scalar error, not an ansatz. -/
def higgsRemainder (d : Data) (p : Point) : Fields :=
  ![gradientError d p 2 • T,
    ((Real.exp (-scalarRemainder d p)-1)/p 3) • boundaryT1 d (boundaryPoint p),
    ((Real.exp (-scalarRemainder d p)-1)/p 3) • boundaryT2 d (boundaryPoint p),0]

private theorem phase_two_jet (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q=>boundaryT2 d (boundaryPoint q) k) p axis
      (-KWTargetFermiProfileTangential.phaseRate d p axis*boundaryT1 d (boundaryPoint p) k) := by
  have h1:=KWTargetFermiProfileTangential.phase_has_coord_derivatives d p ho axis 1
  have h2:=KWTargetFermiProfileTangential.phase_has_coord_derivatives d p ho axis 2
  unfold HasCoordDeriv at h1 h2 ⊢
  fin_cases k
  · simpa [slice,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply] using hasDerivAt_const (p axis) (0:ℝ)
  · convert h2.neg using 1 <;> simp [slice,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply]
    rfl
  · convert h1 using 1
    simp [slice,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply]
def higgsRemainderJet (d : Data) (p : Point) (axis : Fin 4) : Fields :=
  let h:=Real.exp (-scalarRemainder d p)
  let v:=timeSpatial (gradientError d p) axis
  let z:=(if axis=3 then 1 else 0 : ℝ)
  let b:=(h-1)/p 3
  let db:= -h*v/p 3-(h-1)*z/(p 3)^2
  ![timeSpatial (hessianError d p 2) axis • T,
    db • boundaryT1 d (boundaryPoint p)+
      (b*KWTargetFermiProfileTangential.phaseRate d p axis) • boundaryT2 d (boundaryPoint p),
    db • boundaryT2 d (boundaryPoint p)-
      (b*KWTargetFermiProfileTangential.phaseRate d p axis) • boundaryT1 d (boundaryPoint p),0]

/-- Actual first derivatives of b, using precisely V, gradientError and
hessianError plus the certified phase rate. There is no third scalar jet. -/
theorem higgs_remainder_jets (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) (axis i : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q=>higgsRemainder d q i k) p axis (higgsRemainderJet d p axis i k) := by
  have hv:=scalar_remainder_jets d hs p hp ho axis
  have he:=KWStaticKWDerivatives.hasCoordDeriv_exp_neg hv
  have hy : HasCoordDeriv (fun q : Point=>q 3) p axis (if axis=3 then 1 else 0) := by
    unfold HasCoordDeriv
    fin_cases axis
    · exact hasDerivAt_const (p 0) (p 3)
    · exact hasDerivAt_const (p 1) (p 3)
    · exact hasDerivAt_const (p 2) (p 3)
    · simpa [slice] using hasDerivAt_id (p 3)
  have hh:=((he.sub_const 1).div hy (by simpa only [KWStaticKWDerivatives.slice_center] using ne_of_gt hp))
  have hb : HasCoordDeriv (fun q=>(Real.exp (-scalarRemainder d q)-1)/q 3) p axis
      (-Real.exp (-scalarRemainder d p)*timeSpatial (gradientError d p) axis/p 3-
        (Real.exp (-scalarRemainder d p)-1)*(if axis=3 then 1 else 0)/(p 3)^2) := by
    unfold HasCoordDeriv
    convert hh using 1
    simp only [KWStaticKWDerivatives.slice_center]
    have hn : p 3≠0 := ne_of_gt (show 0<p 3 from hp)
    field_simp [hn]
    split_ifs <;> ring
  have h1:=KWTargetFermiProfileTangential.phase_has_coord_derivatives d p ho axis k
  have h2:=phase_two_jet d p ho axis k
  fin_cases i
  · unfold HasCoordDeriv
    convert (gradient_error_all_jets d hs p hp ho axis 2).mul_const (T k) using 1
  · convert KWStaticKWDerivatives.hasCoordDeriv_mul hb h1 using 1
    simp [higgsRemainder,higgsRemainderJet,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    ring
  · convert KWStaticKWDerivatives.hasCoordDeriv_mul hb h2 using 1
    simp [higgsRemainder,higgsRemainderJet,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring
  · exact hasDerivAt_const _ _

open KWOrdinaryFrameFields KWOrdinaryDirections
open KWTargetFermiConnectionJets (regularizer regularizer_smooth_at)

def secondRegularizer (d : Data) (p : Point) : Vec :=
  ![0,-regularizer d p 2,regularizer d p 1]

private theorem frame_omega_differentiable (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (a b : Fin 3) (i : Fin 4) :
    DifferentiableAt ℝ (fun q=>frameOmega d s q a b i) p := by
  have hE:=(frame_direction_smooth d hd s hg).differentiable (by norm_num) p
  have hb : Differentiable ℝ (boundaryPoint : Point→BoundaryPoint) := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j <;> exact differentiable_apply _
  have hW (k : Fin 3) : DifferentiableAt ℝ (fun q=>directionalOmega d s q a b k) p := by
    apply DifferentiableAt.sum
    intro j _
    have hdir := differentiableAt_pi.mp (differentiableAt_pi.mp hE k.castSucc) j.castSucc
    have heq : (fun q : Point=>frameDirection d s q k.castSucc j.castSucc)=
        (fun q=>direction d s q k j) := by
      funext q
      fin_cases k <;> fin_cases j <;> rfl
    rw [heq] at hdir
    have hom:=(KWTargetFrameConnectionSmoothness.omega_smooth d hd s hg a b j).differentiable
      (by norm_num) (boundaryPoint p)
    exact hdir.mul (hom.comp p hb.differentiableAt)
  fin_cases i
  · exact hW 0
  · exact hW 1
  · exact hW 2
  · exact differentiableAt_const _

private theorem regularizer_two_differentiable (d : Data) (p : Point) (hp : p∈halfSpace) (k : Fin 3) :
    DifferentiableAt ℝ (fun q=>secondRegularizer d q k) p := by
  have h:=(regularizer_smooth_at d p hp).differentiableAt (by norm_num)
  fin_cases k
  · exact differentiableAt_const _
  · exact (differentiableAt_pi.mp h 2).neg
  · exact differentiableAt_pi.mp h 1

private theorem connection_as_regularizers (d : Data) (s : Amplitude) (p : Point) (i : Fin 4) :
    connectionCoefficients d s p i=
      (frameDirection d s p i 1*gradient (U d) 1 p-frameDirection d s p i 2*gradient (U d) 0 p) • T+
      frameOmega d s p 1 0 i • secondRegularizer d p+
      frameOmega d s p 2 1 i • T+frameOmega d s p 0 2 i • regularizer d p := by
  ext k
  fin_cases k <;> simp [connectionCoefficients,secondRegularizer,regularizer,M1,M2,T,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,div_eq_mul_inv] <;> ring

def connectionJet (d : Data) (s : Amplitude) (p : Point) (axis i : Fin 4) : Vec :=
  ((coordDeriv (fun q=>frameDirection d s q i 1) p axis*gradient (U d) 1 p+
    frameDirection d s p i 1*coordDeriv (gradient (U d) 1) p axis)-
   (coordDeriv (fun q=>frameDirection d s q i 2) p axis*gradient (U d) 0 p+
    frameDirection d s p i 2*coordDeriv (gradient (U d) 0) p axis)) • T+
  coordDeriv (fun q=>frameOmega d s q 1 0 i) p axis • secondRegularizer d p+
  frameOmega d s p 1 0 i • (fun k=>coordDeriv (fun q=>secondRegularizer d q k) p axis)+
  coordDeriv (fun q=>frameOmega d s q 2 1 i) p axis • T+
  coordDeriv (fun q=>frameOmega d s q 0 2 i) p axis • regularizer d p+
  frameOmega d s p 0 2 i • (fun k=>coordDeriv (fun q=>regularizer d q k) p axis)

/-- Literal connection jets, with actual inverse-frame and spin derivatives.
Only the x,w scalar gradients are differentiated: no U_yy or third derivative
has been introduced. Every derivative in this expression is canonical. -/
theorem connection_coefficient_jets (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (p : Point) (hp : p∈halfSpace)
    (axis i : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q=>connectionCoefficients d s q i k) p axis (connectionJet d s p axis i k) := by
  have hE:=(frame_direction_smooth d hd s hg).differentiable (by norm_num) p
  have he (j : Fin 4):=has_coord_self (differentiableAt_pi.mp (differentiableAt_pi.mp hE i) j) axis
  have hg' (j : Fin 3):=has_coord_self
    ((KWTargetJointApproximation.gradient_smooth_at d hs p hp j).differentiableAt (by norm_num)) axis
  have hw (a b : Fin 3):=has_coord_self (frame_omega_differentiable d hd s hg p a b i) axis
  have hj1:=has_coord_self (differentiableAt_pi.mp
    ((regularizer_smooth_at d p hp).differentiableAt (by norm_num)) k) axis
  have hj2:=has_coord_self (regularizer_two_differentiable d p hp k) axis
  have ht:=KWStaticKWDerivatives.hasCoordDeriv_const (T k) p axis
  have hgrad:=((KWStaticKWDerivatives.hasCoordDeriv_mul (he 1) (hg' 1)).sub
    (KWStaticKWDerivatives.hasCoordDeriv_mul (he 2) (hg' 0)))
  have hh:=((((hgrad.mul_const (T k)).add
    (KWStaticKWDerivatives.hasCoordDeriv_mul (hw 1 0) hj2)).add
    (KWStaticKWDerivatives.hasCoordDeriv_mul (hw 2 1) ht)).add
    (KWStaticKWDerivatives.hasCoordDeriv_mul (hw 0 2) hj1))
  have hf : (fun q=>connectionCoefficients d s q i k)=
      (fun q=>(frameDirection d s q i 1*gradient (U d) 1 q-
        frameDirection d s q i 2*gradient (U d) 0 q)*T k+
        frameOmega d s q 1 0 i*secondRegularizer d q k+
        frameOmega d s q 2 1 i*T k+frameOmega d s q 0 2 i*regularizer d q k) := by
    funext q
    rw [connection_as_regularizers]
    rfl
  rw [hf]
  unfold HasCoordDeriv
  convert hh using 1
  simp [connectionJet,KWStaticKWDerivatives.slice_center,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

def poleHiggs (d : Data) (p : Point) : Fields :=
  ![(p 3)⁻¹ • T,(p 3)⁻¹ • boundaryT1 d (boundaryPoint p),
    (p 3)⁻¹ • boundaryT2 d (boundaryPoint p),0]

/-- The remainder is the actual fixed scalar Higgs field minus its actual
ordinary pole, not merely a function with matching decay. -/
theorem higgs_remainder_decomposition (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    (staticBackground d).2 p=poleHiggs d p+higgsRemainder d p := by
  have h:=KWOrdinaryCollarDecomposition.higgs_decomposition d 0 (boundaryPoint p) (p 3) hp ho
  have he : extendPoint (boundaryPoint p) (p 3)=p := by ext i; fin_cases i <;> rfl
  rw [collar_zero,he,←scalar_remainder_eq d p hp ho] at h
  rw [h]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [poleHiggs,higgsRemainder,ordinaryTau_zero,theta_zero,extendCovector,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,T,Matrix.vecHead,Matrix.vecTail,div_eq_mul_inv]

end KWActualRemainderJets
