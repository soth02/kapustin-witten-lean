import ActualRemainderJets
import SharedConnectionJetExpansion
import ActualSourceDifference

/-! Realize the finite leading-pole cancellation with the actual scalar Higgs
field and its actual directional derivatives. No scalar PDE or decay estimate
is used here. Physical-coordinate interpretation retains the038 transport
hypotheses; the unrestricted connection jet stays the actual full jet. -/
noncomputable section
namespace KWActualLeadingSource
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWTargetFermiResidual KWOrdinaryLeadingCancellation
open KWActualRemainderJets KWOrdinaryFrameFields KWActualFrameDerivative
open KWActualSourceTransport KWActualSourceDifference KWTargetOrdinaryTrace
open KWTargetFermiProfileTangential KWSharedConnectionJetExpansion
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice)
open Set Filter
open scoped Topology ContDiff

def phaseC (d : Data) (p : Point) : ℝ := Pr d p/boundaryModulus d (boundaryPoint p)
def phaseS (d : Data) (p : Point) : ℝ := Pi d p/boundaryModulus d (boundaryPoint p)
def phaseXi (d : Data) (s : Amplitude) (p : Point) : Vec :=
  fun i=>∑axis:Fin 4,frameDirection d s p i.castSucc axis*phaseRate d p axis

private theorem phase_smooth (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (phaseC d) p ∧
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (phaseS d) p := by
  have hr : Pr d=(fun p : Point=>(p 1)^2-(p 2)^2-d.a^2) := by
    funext p
    simp [Pr,roots,KWScalarCoordinateBridge.polyRe,KWComplexRootPotential.polynomial,
      KWComplexRootPotential.factor]
    ring
  have hi : Pi d=(fun p : Point=>2*p 1*p 2) := by
    funext p
    simp [Pi,roots,KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,
      KWComplexRootPotential.factor]
    ring
  have hPr : ContDiff ℝ (∞ : WithTop ℕ∞) (Pr d) := by
    rw [hr]
    exact (((contDiff_apply ℝ ℝ 1).pow 2).sub ((contDiff_apply ℝ ℝ 2).pow 2)).sub contDiff_const
  have hPi : ContDiff ℝ (∞ : WithTop ℕ∞) (Pi d) := by
    rw [hi]
    exact (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).mul (contDiff_apply ℝ ℝ 2)
  have hs : (boundaryModulus d (boundaryPoint p))^2=(Pr d p)^2+(Pi d p)^2 :=
    Real.sq_sqrt (by positivity)
  have hm : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q=>boundaryModulus d (boundaryPoint q)) p :=
    ((hPr.pow 2).add (hPi.pow 2)).contDiffAt.sqrt (by nlinarith [show 0<boundaryModulus d (boundaryPoint p) from ho])
  exact ⟨hPr.contDiffAt.div hm (ne_of_gt ho),hPi.contDiffAt.div hm (ne_of_gt ho)⟩

theorem phase_unit (d : Data) (p : Point) (ho : boundaryPoint p∈ordinaryBoundary d) :
    phaseC d p^2+phaseS d p^2=1 := by
  have hm : (boundaryModulus d (boundaryPoint p))^2=(Pr d p)^2+(Pi d p)^2 :=
    Real.sq_sqrt (by positivity)
  unfold phaseC phaseS
  have hn : boundaryModulus d (boundaryPoint p)≠0:=ne_of_gt ho
  field_simp [hn]
  exact hm.symm

theorem pole_eq_leading (d : Data) (p : Point) :
    poleHiggs d p=leadingPhi (phaseC d p) (phaseS d p) (p 3) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [poleHiggs,leadingPhi,triple,phaseC,phaseS,boundaryT1,boundaryT2,M1,M2,
      KWTargetApproximation.T,KWTargetFermiResidual.T,
      show Pr d (extendPoint (boundaryPoint p) 0)=Pr d p from rfl,
      show Pi d (extendPoint (boundaryPoint p) 0)=Pi d p from rfl,
      Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem pole_smooth (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (poleHiggs d) p := by
  have hy : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q:Point=>(q 3)⁻¹) p:=
    ((contDiff_apply ℝ ℝ 3).contDiffAt.inv (ne_of_gt hp))
  obtain ⟨hc,hs⟩:=phase_smooth d p ho
  have he : poleHiggs d=(fun q=>leadingPhi (phaseC d q) (phaseS d q) (q 3)) :=
    funext (pole_eq_leading d)
  rw [he]
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro k
  fin_cases i <;> fin_cases k
  all_goals simp [leadingPhi,triple,KWTargetFermiResidual.T,Pi.smul_apply,smul_eq_mul]
  all_goals first
    | exact hy
    | exact hy.mul hc
    | exact hy.mul hs
    | exact hy.mul hs.neg
    | exact (hy.mul hs).neg
    | exact (contDiffAt_const : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun _:Point=>(0:ℝ)) p)

private theorem coordinate_fderiv (A : Field) (p : Point)
    (hA : DifferentiableAt ℝ A p) (J : Jets)
    (hJ : ∀axis i k,HasCoordDeriv (fun q=>A q i k) p axis (J axis i k)) (axis : Fin 4) :
    fderiv ℝ A p (coordinateVector axis)=J axis := by
  have hp : HasDerivAt (fun t:ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk:k=axis
    · subst k; simpa [coordinateVector] using hasDerivAt_id (p axis)
    · simpa [Function.update_of_ne hk,coordinateVector,Pi.single_eq_of_ne hk] using
        hasDerivAt_const (p axis) (p k)
  have hA' : HasFDerivAt A (fderiv ℝ A p) (Function.update p axis (p axis)) := by simpa using hA.hasFDerivAt
  have hh:=hA'.comp_hasDerivAt (p axis) hp
  ext i k
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hh i) k).unique (hJ axis i k)

private theorem directional_fderiv (A : Field) (p : Point)
    (hA : DifferentiableAt ℝ A p) (J : Jets)
    (hJ : ∀axis i k,HasCoordDeriv (fun q=>A q i k) p axis (J axis i k)) (v : Point) :
    fderiv ℝ A p v=∑axis:Fin 4,v axis • J axis := by
  have hv : v=∑axis:Fin 4,v axis • coordinateVector axis := by
    ext k
    simp [coordinateVector,Pi.single_apply]
  calc
    fderiv ℝ A p v=fderiv ℝ A p (∑axis:Fin 4,v axis • coordinateVector axis):=congrArg _ hv
    _=∑axis:Fin 4,v axis • J axis:=?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro axis _
  rw [map_smul,coordinate_fderiv A p hA J hJ]

private theorem phase_two_jet (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q=>boundaryT2 d (boundaryPoint q) k) p axis
      (-phaseRate d p axis*boundaryT1 d (boundaryPoint p) k) := by
  have h1:=phase_has_coord_derivatives d p ho axis 1
  have h2:=phase_has_coord_derivatives d p ho axis 2
  unfold HasCoordDeriv at h1 h2 ⊢
  fin_cases k
  · simpa [slice,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply] using hasDerivAt_const (p axis) (0:ℝ)
  · convert h2.neg using 1 <;> simp [slice,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply]
    rfl
  · convert h1 using 1
    simp [slice,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply]

def poleCoordinateJet (d : Data) (p : Point) : Jets :=
  fun axis i=>(phaseRate d p axis/p 3) •
      bracket KWTargetFermiResidual.T (triple (phaseC d p) (phaseS d p) i)-
    (if axis=3 then (p 3)⁻¹^2 else 0) • triple (phaseC d p) (phaseS d p) i

private theorem pole_coordinate_jets (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis i : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q=>poleHiggs d q i k) p axis (poleCoordinateJet d p axis i k) := by
  have hy : HasCoordDeriv (fun q:Point=>q 3) p axis (if axis=3 then 1 else 0) := by
    unfold HasCoordDeriv
    fin_cases axis
    · exact hasDerivAt_const (p 0) (p 3)
    · exact hasDerivAt_const (p 1) (p 3)
    · exact hasDerivAt_const (p 2) (p 3)
    · simpa [slice] using hasDerivAt_id (p 3)
  have hinv : HasCoordDeriv (fun q:Point=>(q 3)⁻¹) p axis
      (-(if axis=3 then 1 else 0)/(p 3)^2) := by
    simpa only [KWStaticKWDerivatives.slice_center] using
      hy.inv (by simpa only [KWStaticKWDerivatives.slice_center] using ne_of_gt (show 0<p 3 from hp))
  have ht:=KWStaticKWDerivatives.hasCoordDeriv_const (KWTargetApproximation.T k) p axis
  have h1:=phase_has_coord_derivatives d p ho axis k
  have h2:=phase_two_jet d p ho axis k
  have hPr : Pr d (extendPoint (boundaryPoint p) 0)=Pr d p:=rfl
  have hPi : Pi d (extendPoint (boundaryPoint p) 0)=Pi d p:=rfl
  fin_cases i
  · convert KWStaticKWDerivatives.hasCoordDeriv_mul hinv ht using 1
    fin_cases k <;> simp [poleCoordinateJet,triple,bracket,KWTargetFermiResidual.T,
      KWTargetApproximation.T,KWStaticKWDerivatives.slice_center,Pi.smul_apply,smul_eq_mul]
    all_goals split_ifs <;> simp <;> ring
  · convert KWStaticKWDerivatives.hasCoordDeriv_mul hinv h1 using 1
    fin_cases k <;> simp [poleCoordinateJet,triple,bracket,phaseC,phaseS,
      KWTargetFermiResidual.T,KWStaticKWDerivatives.slice_center,Pi.smul_apply,smul_eq_mul,
      boundaryT1,boundaryT2,M1,M2,hPr,hPi,div_eq_mul_inv]
    all_goals split_ifs <;> simp <;> ring
  · convert KWStaticKWDerivatives.hasCoordDeriv_mul hinv h2 using 1
    fin_cases k <;> simp [poleCoordinateJet,triple,bracket,phaseC,phaseS,
      KWTargetFermiResidual.T,KWStaticKWDerivatives.slice_center,Pi.smul_apply,smul_eq_mul,
      boundaryT1,boundaryT2,M1,M2,hPr,hPi,div_eq_mul_inv]
    all_goals split_ifs <;> simp <;> ring
  · fin_cases k <;> simpa [HasCoordDeriv,slice,poleHiggs,poleCoordinateJet,triple,bracket,
      KWTargetFermiResidual.T,Pi.smul_apply,smul_eq_mul] using hasDerivAt_const (p axis) (0:ℝ)

private theorem frame_height (d : Data) (s : Amplitude) (hg : ValidGeometry d s) (p : Point) (i : Fin 4) :
    frameDirection d s p i 3=(if i=3 then 1 else 0) := by
  fin_cases i <;> simp [frameDirection,KWOrdinaryDirections.direction_height_zero d s hg,
    coordinateVector,Pi.single_apply]

private theorem frame_phase (d : Data) (s : Amplitude) (p : Point) (i : Fin 4) :
    (∑axis:Fin 4,frameDirection d s p i axis*phaseRate d p axis)=extendPhase (phaseXi d s p) i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · simp [frameDirection,coordinateVector,Pi.single_apply,phaseRate,extendPhase]

/-- The supplied finite model derivative is now the actual canonical
directional derivative of the actual pole field. -/
theorem pole_directional_jets (d : Data) (s : Amplitude) (hg : ValidGeometry d s) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) :
    directionalJets d s (poleHiggs d) p=
      leadingDPhi (phaseXi d s p) (phaseC d p) (phaseS d p) (p 3) := by
  funext i
  rw [directionalJets,directional_fderiv _ _ ((pole_smooth d p hp ho).differentiableAt (by norm_num))
    (poleCoordinateJet d p) (pole_coordinate_jets d p hp ho)]
  ext j k
  simp only [poleCoordinateJet,leadingDPhi,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑axis:Fin 4,frameDirection d s p i axis *
      (phaseRate d p axis/p 3*bracket KWTargetFermiResidual.T (triple (phaseC d p) (phaseS d p) j) k))=
      (extendPhase (phaseXi d s p) i/p 3)*bracket KWTargetFermiResidual.T (triple (phaseC d p) (phaseS d p) j) k := by
    simp only [div_eq_mul_inv]
    simp_rw [←mul_assoc]
    rw [←Finset.sum_mul,←Finset.sum_mul,frame_phase]
  rw [h1]
  congr 1
  simp only [ite_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,frame_height d s hg]
  split_ifs with hi <;> simp [frame_height d s hg,hi]

private theorem decomposition_eventually (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    (staticBackground d).2 =ᶠ[𝓝 p] (poleHiggs d+higgsRemainder d) := by
  have hm : Continuous (fun q:Point=>boundaryModulus d (boundaryPoint q)) := by
    unfold boundaryModulus Pr Pi roots KWScalarCoordinateBridge.polyRe
      KWScalarCoordinateBridge.polyIm KWComplexRootPotential.polynomial
      KWComplexRootPotential.factor extendPoint boundaryPoint
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
    fun_prop
  have heh : ∀ᶠq in 𝓝 p,0<q 3 :=
    (continuous_apply 3).continuousAt.eventually (eventually_gt_nhds (show 0<p 3 from hp))
  have heo : ∀ᶠq in 𝓝 p,0<boundaryModulus d (boundaryPoint q) :=
    hm.continuousAt.eventually (eventually_gt_nhds (show 0<boundaryModulus d (boundaryPoint p) from ho))
  filter_upwards [heh,heo] with q hq hqo
  exact higgs_remainder_decomposition d q hq hqo

/-- The actual remainder is differentiable because the actual smooth Higgs
field equals pole plus remainder throughout a neighborhood of this point. -/
theorem remainder_differentiable (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) :
    DifferentiableAt ℝ (higgsRemainder d) p := by
  have hstatic : DifferentiableAt ℝ (staticBackground d).2 p:=
    ((KWTargetJointApproximation.static_smooth_at d hs p hp).snd).differentiableAt (by norm_num)
  have hn:=(pole_smooth d p hp ho).differentiableAt (by norm_num)
  apply (hstatic.sub hn).congr_of_eventuallyEq
  filter_upwards [decomposition_eventually d p hp ho] with q hq
  change higgsRemainder d q=(staticBackground d).2 q-poleHiggs d q
  rw [hq]
  simp

/-- Canonical directional derivatives of the actual Higgs remainder are
the contraction of its certified coordinate derivatives. -/
theorem remainder_directional_jets (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (i : Fin 4) :
    directionalJets d s (higgsRemainder d) p i=
      ∑axis:Fin 4,frameDirection d s p i axis • higgsRemainderJet d p axis :=
  directional_fderiv _ _ (remainder_differentiable d hs p hp ho)
    (higgsRemainderJet d p) (higgs_remainder_jets d hs p hp ho) _

/-- Actual first Higgs jets split into the certified pole jets and canonical
directional derivatives of b; the latter have the scalar order-two formula
already proved in ActualRemainderJets. -/
theorem higgs_directional_decomposition (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) :
    directionalJets d s (staticBackground d).2 p=
      leadingDPhi (phaseXi d s p) (phaseC d p) (phaseS d p) (p 3)+
        directionalJets d s (higgsRemainder d) p := by
  rw [←pole_directional_jets d s hg p hp ho]
  funext i
  unfold directionalJets
  rw [(decomposition_eventually d p hp ho).fderiv_eq]
  change fderiv ℝ (fun q=>poleHiggs d q+higgsRemainder d q) p _=_
  rw [fderiv_add ((pole_smooth d p hp ho).differentiableAt (by norm_num))
      (remainder_differentiable d hs p hp ho),ContinuousLinearMap.add_apply]
  rfl

def leadingConnection (d : Data) (s : Amplitude) (p : Point) : Fields :=
  leadingA (actualSpin d s p) (phaseXi d s p) (phaseC d p) (phaseS d p)

theorem leading_connection_formula (d : Data) (s : Amplitude) (p : Point) (i : Fin 4) :
    leadingConnection d s p i=
      (frameDirection d s p i 1*referenceTangential d (boundaryPoint p) 1-
        frameDirection d s p i 2*referenceTangential d (boundaryPoint p) 0) • KWTargetApproximation.T+
      frameOmega d s p 1 0 i • boundaryT2 d (boundaryPoint p)+
      frameOmega d s p 2 1 i • KWTargetApproximation.T+
      frameOmega d s p 0 2 i • boundaryT1 d (boundaryPoint p) := by
  have hPr : Pr d (extendPoint (boundaryPoint p) 0)=Pr d p:=rfl
  have hPi : Pi d (extendPoint (boundaryPoint p) 0)=Pi d p:=rfl
  have h31 : frameDirection d s p 3 1=0 := by simp [frameDirection,coordinateVector,Pi.single_apply]
  have h32 : frameDirection d s p 3 2=0 := by simp [frameDirection,coordinateVector,Pi.single_apply]
  ext k
  fin_cases i <;> fin_cases k
  all_goals simp [leadingConnection,leadingA,extendSpin,extendPhase,phaseXi,phaseRate,
    phaseC,phaseS,triple,actualSpin,actualOmega4,extendCovector,frameOmega,
    boundaryT1,boundaryT2,M1,M2,KWTargetApproximation.T,KWTargetFermiResidual.T,
    hPr,hPi,h31,h32,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,div_eq_mul_inv]
  all_goals ring

def connectionRemainder (d : Data) (s : Amplitude) (p : Point) : Fields :=
  connectionCoefficients d s p-leadingConnection d s p

def realizedLeadingSource (d : Data) (s : Amplitude) (p : Point) : Fin 7→Vec :=
  frameSource (frameStructure (actualSpin d s p)) (divergences (actualSpin d s p))
      (leadingConnection d s p) 0 (directionalJets d s (connectionCoefficients d s) p) 0+
    sourceIncrement (frameStructure (actualSpin d s p)) (divergences (actualSpin d s p))
      (leadingConnection d s p) (leadingPhi (phaseC d p) (phaseS d p) (p 3))
      (connectionRemainder d s p) (higgsRemainder d p)
      (directionalJets d s (higgsRemainder d) p)

/-- The finite leading cancellation now applies to the actual source. The
remaining curvature slot is the actual full connection derivative; no
derivative of the auxiliary B or a has been substituted or assumed. -/
theorem actual_leading_source (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) :
    actualFrameSource d s p=realizedLeadingSource d s p := by
  have ha : leadingConnection d s p+connectionRemainder d s p=connectionCoefficients d s p := by
    unfold connectionRemainder
    abel
  have hphi:=higgs_remainder_decomposition d p hp ho
  rw [pole_eq_leading] at hphi
  have hh:=leading_shared_jet (actualSpin d s p) (phaseXi d s p)
    (phaseC d p) (phaseS d p) (p 3) (phase_unit d p ho) (ne_of_gt (show 0<p 3 from hp))
    (connectionRemainder d s p) (higgsRemainder d p)
    (directionalJets d s (connectionCoefficients d s) p) (directionalJets d s (higgsRemainder d) p)
  change frameSource _ _ (leadingConnection d s p+connectionRemainder d s p)
    _ _ _=realizedLeadingSource d s p at hh
  rw [ha,←hphi,←higgs_directional_decomposition d hs s hg p hp ho] at hh
  exact hh

end KWActualLeadingSource
