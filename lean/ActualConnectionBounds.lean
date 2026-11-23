import ActualRemainderJets
import ActualLeadingSource
import RegularizerFieldBounds
import ConnectionGeometryPolynomial
import OrdinaryReferenceBounds
import OrdinaryUniformJets
import OrdinaryGeometryBounds
noncomputable section
namespace KWActualConnectionBounds
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryTrace KWTargetOrdinaryBound KWTargetScalarResidualInput
open KWStaticKWReconstruction KWStaticKWAlgebra KWOrdinaryTransitionRegion
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice timeSpatial coordDeriv_eq)
open Set Filter
open scoped Topology ContDiff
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

private theorem coordinate_fderiv {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (axis : Fin 4) :
    coordDeriv f p axis=fderiv ℝ f p (Pi.single axis 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (Function.update p axis (p axis)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p axis) (hasDerivAt_update p axis (p axis))).deriv

private theorem reference_height_independent (d : Data) (q : BoundaryPoint) (y : ℝ)
    (i : Fin 2) (axis : Fin 4) :
    coordDeriv (fun p=>referenceTangential d (boundaryPoint p) i) (extendPoint q y) axis=
    coordDeriv (fun p=>referenceTangential d (boundaryPoint p) i) (extendPoint q 0) axis := by
  fin_cases axis
  · rfl
  · rfl
  · rfl
  · change deriv (fun _ : ℝ=>referenceTangential d q i) y=
      deriv (fun _ : ℝ=>referenceTangential d q i) 0
    simp

/-- The actual logarithmic reference gradient and its canonical first derivatives
are bounded uniformly at every height over the fixed ordinary compact region. -/
theorem reference_jet_bounds (d : Data) (hd : ValidData d) :
    ∃C:ℝ, 0≤C ∧ ∀q∈ordinaryRegion d, ∀y:ℝ, ∀i:Fin 2,
      |referenceTangential d q i|≤C ∧ ∀axis:Fin 4,
      |coordDeriv (fun p=>referenceTangential d (boundaryPoint p) i)
        (extendPoint q y) axis|≤C := by
  let f : Point→Fin 2→ℝ := fun p=>referenceTangential d (boundaryPoint p)
  let K := (fun q:BoundaryPoint=>extendPoint q 0) '' ordinaryRegion d
  have hK : IsCompact K := (ordinary_compact d hd).image (by apply continuous_pi; intro i; fin_cases i <;> first | exact continuous_apply _ | exact continuous_const)
  have hreg (p : Point) (hp:p∈K) : ContDiffAt ℝ (∞ : WithTop ℕ∞) f p := by
    obtain ⟨q,hq,rfl⟩:=hp
    apply contDiffAt_pi.mpr
    intro i
    exact reference_gradient_smooth d (extendPoint q 0)
      (by simpa [boundaryPoint,extendPoint] using ordinary_region_off_roots d hd hq) i
  have hc : ContinuousOn (fun p=>(f p,fderiv ℝ f p)) K := by
    intro p hp
    have hf:=hreg p hp
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
      hf.fderiv_right (by norm_num; exact WithTop.coe_le_coe.mpr le_top)
    exact (hf.continuousAt.prodMk hdf.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro q hq y i
  have hp : extendPoint q 0∈K := ⟨q,hq,rfl⟩
  have hb:=norm_prod_le_iff.mp ((hB _ hp).trans (le_max_left B 0))
  constructor
  · exact (norm_le_pi_norm (f (extendPoint q 0)) i).trans hb.1
  · intro axis
    rw [reference_height_independent]
    have hi : DifferentiableAt ℝ (fun p=>referenceTangential d (boundaryPoint p) i)
        (extendPoint q 0) :=
      (reference_gradient_smooth d _ (by simpa [boundaryPoint,extendPoint] using ordinary_region_off_roots d hd hq) i).differentiableAt (by norm_num)
    rw [coordinate_fderiv hi]
    have he : fderiv ℝ (fun p=>referenceTangential d (boundaryPoint p) i) (extendPoint q 0)=
        (ContinuousLinearMap.proj i).comp (fderiv ℝ f (extendPoint q 0)) :=
      ((ContinuousLinearMap.proj i : (Fin 2→ℝ)→L[ℝ]ℝ).hasFDerivAt.comp _
        ((hreg _ hp).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [he]
    change |(fderiv ℝ f (extendPoint q 0) (Pi.single axis 1)) i|≤_
    exact (norm_le_pi_norm _ i).trans
      (((fderiv ℝ f (extendPoint q 0)).le_opNorm _).trans (by
        simpa only [Pi.norm_single,norm_one,mul_one] using hb.2))

private theorem tangent_gradient_derivative (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp:p∈halfSpace) (ho:boundaryPoint p∈ordinaryBoundary d)
    (i : Fin 2) (axis : Fin 4) :
    coordDeriv (gradient (U d) i.castSucc) p axis=
      timeSpatial (hessianError d p i.castSucc) axis+
      coordDeriv (fun p=>referenceTangential d (boundaryPoint p) i) p axis := by
  have herr:=KWActualRemainderJets.gradient_error_all_jets d hs p hp ho axis i.castSucc
  have href:HasCoordDeriv (fun p=>referenceTangential d (boundaryPoint p) i) p axis
      (coordDeriv (fun p=>referenceTangential d (boundaryPoint p) i) p axis) := by
    have hi:=(reference_gradient_smooth d p ho i).differentiableAt (by norm_num)
    have hu : DifferentiableAt ℝ (fun p=>referenceTangential d (boundaryPoint p) i)
        (Function.update p axis (p axis)) := by simpa using hi
    exact (hu.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt).hasDerivAt
  have hh : HasCoordDeriv (fun p=>gradientError d p i.castSucc+referenceTangential d (boundaryPoint p) i) p axis _ := herr.add href
  have he : (fun p=>gradientError d p i.castSucc+referenceTangential d (boundaryPoint p) i)=
      gradient (U d) i.castSucc := by
    funext p
    fin_cases i <;> simp [gradientError]
  rw [he] at hh
  exact coordDeriv_eq hh

/-- Actual tangential scalar gradients stay bounded, and their canonical
first derivatives satisfy the supplied second-order collar rate. The
logarithmic reference derivatives are proved bounded, not assumed. -/
theorem scalar_jet_bounds (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (beta : ℝ) (hb1:1<beta) (hb2:beta<2) (hj:ThinScalarJets d beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ eta≤1 ∧ ∃C:ℝ,0≤C ∧
      ∀q∈ordinaryRegion d,∀y:ℝ,0<y→y<eta→∀i:Fin 2,
      |gradient (U d) i.castSucc (extendPoint q y)|≤C ∧
      |gradientError d (extendPoint q y) i.castSucc|≤C*y^(beta-1) ∧
      ∀axis:Fin 4,|coordDeriv (gradient (U d) i.castSucc) (extendPoint q y) axis|
        ≤C*y^(beta-2) := by
  obtain ⟨eta,heta,hetaY,c,hc,hscalar⟩:=
    KWOrdinaryUniformJets.uniform_jets d hd beta (by linarith) hj
  obtain ⟨B,hB,href⟩:=reference_jet_bounds d hd
  refine ⟨min eta 1,lt_min heta zero_lt_one,(min_le_left _ _).trans_lt hetaY,
    min_le_right _ _,c+B,add_nonneg hc hB,?_⟩
  intro q hq y hy hye i
  have hye':y<eta:=hye.trans_le (min_le_left _ _)
  have hy1:y≤1:=(hye.trans_le (min_le_right _ _)).le
  have hp:extendPoint q y∈halfSpace:=hy
  have ho:boundaryPoint (extendPoint q y)∈ordinaryBoundary d := by
    simpa [boundaryPoint,extendPoint] using ordinary_region_off_roots d hd hq
  obtain ⟨_,hg,hh⟩:=hscalar q hq y hy hye'
  have hg' (j:Fin 3):|gradientError d (extendPoint q y) j|≤c*y^(beta-1) := by
    have h:=(le_div_iff₀ hy).mpr (by simpa [mul_comm] using hg j)
    calc _≤c*y^beta/y:=h
         _=c*y^(beta-1):=by rw [mul_div_assoc,Real.rpow_sub hy,Real.rpow_one]
  have hh' (j k:Fin 3):|hessianError d (extendPoint q y) j k|≤c*y^(beta-2) := by
    have h:=(le_div_iff₀ (sq_pos_of_pos hy)).mpr (by simpa [mul_comm] using hh j k)
    calc _≤c*y^beta/y^2:=h
         _=c*y^(beta-2):=by rw [mul_div_assoc,Real.rpow_sub hy,Real.rpow_two]
  have ht:1≤y^(beta-2):=by
    simpa using Real.rpow_le_rpow_of_exponent_ge hy hy1 (show beta-2≤0 by linarith)
  have hgsmall:|gradientError d (extendPoint q y) i.castSucc|≤c :=
    (hg' _).trans (by nlinarith [Real.rpow_le_one hy.le hy1 (show 0≤beta-1 by linarith)])
  have he:gradient (U d) i.castSucc (extendPoint q y)=
      gradientError d (extendPoint q y) i.castSucc+referenceTangential d q i := by
    have hproj : boundaryPoint (extendPoint q y)=q := by ext k; fin_cases k <;> rfl
    fin_cases i <;> simp [gradientError,hproj]
  refine ⟨?_,(hg' _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
    (Real.rpow_nonneg hy.le _)),?_⟩
  · rw [he]
    exact (abs_add _ _).trans (add_le_add hgsmall (href q hq y i).1)
  · intro axis
    rw [tangent_gradient_derivative d hs _ hp ho]
    have hhaxis:|timeSpatial (hessianError d (extendPoint q y) i.castSucc) axis|
        ≤c*y^(beta-2) := by
      fin_cases axis
      · simpa [timeSpatial] using mul_nonneg hc (Real.rpow_nonneg hy.le (beta-2))
      · exact hh' _ 0
      · exact hh' _ 1
      · exact hh' _ 2
    calc _≤|timeSpatial (hessianError d (extendPoint q y) i.castSucc) axis|+
          |coordDeriv (fun p=>referenceTangential d (boundaryPoint p) i) (extendPoint q y) axis|:=abs_add _ _
         _≤c*y^(beta-2)+B:=add_le_add hhaxis ((href q hq y i).2 axis)
         _≤(c+B)*y^(beta-2):=by nlinarith

/-- The compact ordinary collar includes height zero. Geometry and its first
reference derivatives therefore have a uniform amplitude difference bound
which does not deteriorate at the boundary. -/
theorem ordinary_geometry_bounds (d : Data) (hd : ValidData d) :
    ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      ∀q∈ordinaryRegion d,∀y:ℝ,0≤y→y≤d.Y→
      ‖KWOrdinaryGeometryBounds.geometryJet d s (extendPoint q y)‖≤C ∧
      ‖KWOrdinaryGeometryBounds.geometryJet d s (extendPoint q y)-
        KWOrdinaryGeometryBounds.geometryJet d 0 (extendPoint q y)‖≤C*amplitudeSize s := by
  let K := (fun z:BoundaryPoint×ℝ=>extendPoint z.1 z.2) ''
    (ordinaryRegion d ×ˢ Icc 0 d.Y)
  have hc:Continuous (fun z:BoundaryPoint×ℝ=>extendPoint z.1 z.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z:BoundaryPoint×ℝ=>z.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun z:BoundaryPoint×ℝ=>z.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun z:BoundaryPoint×ℝ=>z.1 2)
      exact (continuous_apply 2).comp continuous_fst
    · exact continuous_snd
  have hK:IsCompact K:=((ordinary_compact d hd).prod isCompact_Icc).image hc
  obtain ⟨C,hC,rho,hrho,hbound⟩:=KWOrdinaryGeometryBounds.compact_geometry_package d hd K hK
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs q hq y hy hyY
  have hp:extendPoint q y∈K:=⟨(q,y),⟨hq,hy,hyY⟩,rfl⟩
  exact ⟨(hbound s hs _ hp).1,(hbound s hs _ hp).2.2⟩

open KWOrdinaryGeometryRegularity KWOrdinaryGeometryBounds
open KWConnectionGeometryPolynomial (Geometry FixedData mkData)

private theorem projected_coordinate_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f:Point→E) (p:Point) (hf:DifferentiableAt ℝ f p) (L:E→L[ℝ]ℝ) (axis:Fin 4) :
    coordDeriv (fun q=>L (f q)) p axis=L (fderiv ℝ f p (coordinateVector axis)) := by
  have hh:=L.hasFDerivAt.comp p hf.hasFDerivAt
  change coordDeriv (L ∘ f) p axis=_
  rw [coordinate_fderiv hh.differentiableAt,hh.fderiv]
  rfl

private theorem direction_projection (d:Data) (s:Amplitude) (p:Point)
    (hf:DifferentiableAt ℝ (coefficients d s) p) (a b:Fin 3) (axis:Fin 4) :
    coordDeriv (fun q=>(coefficients d s q).1 a b) p axis=
      (fderiv ℝ (coefficients d s) p (coordinateVector axis)).1 a b := by
  let L : KWConnectionGeometryPolynomial.Coefficients→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj b : (Fin 3→ℝ)→L[ℝ]ℝ).comp
      ((ContinuousLinearMap.proj a : (Fin 3→Fin 3→ℝ)→L[ℝ](Fin 3→ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3→Fin 3→ℝ) (Fin 3→Fin 3→Fin 3→ℝ)))
  exact projected_coordinate_derivative _ p hf L axis

private theorem spin_projection (d:Data) (s:Amplitude) (p:Point)
    (hf:DifferentiableAt ℝ (coefficients d s) p) (a b k:Fin 3) (axis:Fin 4) :
    coordDeriv (fun q=>(coefficients d s q).2 a b k) p axis=
      (fderiv ℝ (coefficients d s) p (coordinateVector axis)).2 a b k := by
  let L : KWConnectionGeometryPolynomial.Coefficients→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj k : (Fin 3→ℝ)→L[ℝ]ℝ).comp
      ((ContinuousLinearMap.proj b : (Fin 3→Fin 3→ℝ)→L[ℝ](Fin 3→ℝ)).comp
      ((ContinuousLinearMap.proj a : (Fin 3→Fin 3→Fin 3→ℝ)→L[ℝ](Fin 3→Fin 3→ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3→Fin 3→ℝ) (Fin 3→Fin 3→Fin 3→ℝ))))
  exact projected_coordinate_derivative _ p hf L axis

private theorem direction_jet_actual (d:Data) (s:Amplitude) (hg:ValidGeometry d s)
    (p:Point) (hf:DifferentiableAt ℝ (coefficients d s) p) (axis:Fin 4) :
    KWConnectionGeometryPolynomial.directionJet (geometryJet d s p) axis=
      (fun i j=>coordDeriv (fun q=>KWOrdinaryFrameFields.frameDirection d s q i j) p axis) := by
  have he (i j:Fin 4) : (fun q=>KWOrdinaryFrameFields.frameDirection d s q i j)=
      (fun q=>KWConnectionGeometryPolynomial.direction (geometryJet d s q) i j) := by
    funext q
    rw [KWConnectionGeometryPolynomial.direction_actual d s hg]
  ext i j
  rw [he]
  fin_cases i <;> fin_cases j <;>
    simp only [KWConnectionGeometryPolynomial.directionJet,KWConnectionGeometryPolynomial.direction,
      extendPoint,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_succ,Pi.zero_apply]
  all_goals first
    | exact (direction_projection d s p hf _ _ axis).symm
    | exact (deriv_const _ _).symm

private theorem spin_jet_actual (d:Data) (s:Amplitude) (p:Point)
    (hf:DifferentiableAt ℝ (coefficients d s) p) (axis:Fin 4) (a b:Fin 3) :
    KWConnectionGeometryPolynomial.spinJet (geometryJet d s p) axis a b=
      (fun i=>coordDeriv (fun q=>KWOrdinaryFrameFields.frameOmega d s q a b i) p axis) := by
  ext i
  fin_cases i
  · exact (spin_projection d s p hf a b 0 axis).symm
  · exact (spin_projection d s p hf a b 1 axis).symm
  · exact (spin_projection d s p hf a b 2 axis).symm
  · exact (deriv_const _ _).symm

open KWActualRemainderJets KWOrdinaryFrameFields
open KWTargetFermiConnectionJets (regularizer)

def fixedData (d:Data) (p:Point) : FixedData :=
  mkData (fun i=>gradient (U d) i.castSucc p)
    ![regularizer d p,secondRegularizer d p]
    (fun axis i=>coordDeriv (gradient (U d) i.castSucc) p axis)
    (fun axis j k=>coordDeriv (fun q=> (![regularizer d q,secondRegularizer d q] j) k) p axis) 1

def valueData (d:Data) (p:Point) : FixedData :=
  mkData (fun i=>gradient (U d) i.castSucc p)
    ![regularizer d p,secondRegularizer d p] 0 0 1

private theorem regularizer_second (d:Data) (p:Point) (k:Fin 3) :
    secondRegularizer d p k=M2 d p k/distanceProduct d p := by
  fin_cases k <;> simp [secondRegularizer,regularizer,M1,M2,Pi.smul_apply,smul_eq_mul]
  <;> ring

/-- The finite polynomial is identified with the literal actual connection,
not a supplied coefficient array. -/
theorem connection_polynomial (d:Data) (s:Amplitude) (hg:ValidGeometry d s) (p:Point) :
    KWConnectionGeometryPolynomial.evalA (geometryJet d s p) (valueData d p)=
      connectionCoefficients d s p := by
  ext i k
  simp only [KWConnectionGeometryPolynomial.evalA,valueData,mkData,
    KWConnectionGeometryPolynomial.direction_actual d s hg,
    KWConnectionGeometryPolynomial.spin_actual,connectionCoefficients,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_one,Matrix.cons_val_zero,
    mul_one]
  simp only [show (0:Fin 2).castSucc=(0:Fin 3) from rfl,show (1:Fin 2).castSucc=(1:Fin 3) from rfl]
  rw [regularizer_second]
  simp only [regularizer,Pi.smul_apply,smul_eq_mul]
  ring

/-- Actual canonical connection derivatives, followed by the actual frame
directions, are precisely the finite geometry polynomial. -/
theorem connection_jet_polynomial (d:Data) (hd:ValidData d) (hs:ScalarSmooth d)
    (s:Amplitude) (hg:ValidGeometry d s) (p:Point) (hp:p∈halfSpace)
    (hf:DifferentiableAt ℝ (coefficients d s) p) :
    KWConnectionGeometryPolynomial.evalDirectionalJet (geometryJet d s p) (fixedData d p)=
      (fun a i k=>∑axis:Fin 4,frameDirection d s p a axis*
        coordDeriv (fun q=>connectionCoefficients d s q i k) p axis) := by
  have hjet (axis:Fin 4) :
      KWConnectionGeometryPolynomial.evalJet (geometryJet d s p) (fixedData d p) axis=
        connectionJet d s p axis := by
    ext i k
    simp only [KWConnectionGeometryPolynomial.evalJet,fixedData,mkData,
      KWConnectionGeometryPolynomial.direction_actual d s hg,
      KWConnectionGeometryPolynomial.spin_actual,direction_jet_actual d s hg p hf,
      spin_jet_actual d s p hf,connectionJet,Matrix.cons_val_one,Matrix.cons_val_zero,
      mul_one]
    rfl
  ext a i k
  simp only [KWConnectionGeometryPolynomial.evalDirectionalJet,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,KWConnectionGeometryPolynomial.direction_actual d s hg]
  apply Finset.sum_congr rfl
  intro axis _
  rw [hjet,coordDeriv_eq (connection_coefficient_jets d hd hs s hg p hp axis i k)]

private theorem data_norm_bound (g:Fin 2→ℝ) (J:Fin 2→Vec)
    (dg:Fin 4→Fin 2→ℝ) (dJ:Fin 4→Fin 2→Vec) (z C:ℝ)
    (hC:0≤C) (hg:∀i,|g i|≤C) (hJ:∀i k,|J i k|≤C)
    (hdg:∀a i,|dg a i|≤C) (hdJ:∀a i k,|dJ a i k|≤C) (hz:|z|≤C) :
    ‖mkData g J dg dJ z‖≤C := by
  simp only [mkData,norm_prod_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hC).mpr hg,
    (pi_norm_le_iff_of_nonneg hC).mpr (fun i=>(pi_norm_le_iff_of_nonneg hC).mpr (hJ i)),
    (pi_norm_le_iff_of_nonneg hC).mpr (fun a=>(pi_norm_le_iff_of_nonneg hC).mpr (hdg a)),
    (pi_norm_le_iff_of_nonneg hC).mpr (fun a=>(pi_norm_le_iff_of_nonneg hC).mpr
      (fun i=>(pi_norm_le_iff_of_nonneg hC).mpr (hdJ a i))),hz⟩

/-- The singular derivative data become uniformly bounded after the exact
height rescaling. The value package discards derivative slots which its
polynomial does not use. -/
theorem fixed_data_bounds (d:Data) (hd:ValidData d) (hs:ScalarSmooth d)
    (beta:ℝ) (hb1:1<beta) (hb2:beta<2) (hj:ThinScalarJets d beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ eta≤1 ∧ ∃C:ℝ,0≤C ∧
      ∀q∈ordinaryRegion d,∀y:ℝ,0<y→y<eta→
      ‖valueData d (extendPoint q y)‖≤C ∧
      ‖y^(2-beta) • fixedData d (extendPoint q y)‖≤C := by
  obtain ⟨eta,he,heY,he1,G,hG,hg⟩:=scalar_jet_bounds d hd hs beta hb1 hb2 hj
  obtain ⟨J,hJ,hjreg⟩:=KWRegularizerFieldBounds.regularizer_field_bounds d hd
  let C:=G+J+1
  have hC:0≤C:=by dsimp[C]; positivity
  have hGC:G≤C:=by dsimp[C]; linarith
  have hJC:J≤C:=by dsimp[C]; linarith
  have h1C:1≤C:=by dsimp[C]; linarith
  refine ⟨eta,he,heY,he1,C,hC,?_⟩
  intro q hq y hy hye
  have hyY:y≤d.Y:=(hye.trans heY).le
  have hy1:y≤1:=hye.le.trans he1
  have ht:0≤y^(2-beta):=Real.rpow_nonneg hy.le _
  have ht1:y^(2-beta)≤1:=Real.rpow_le_one hy.le hy1 (by linarith)
  have hcancel:y^(2-beta)*y^(beta-2)=1:=by
    rw [←Real.rpow_add hy]; ring_nf; exact Real.rpow_zero y
  have hv (j:Fin 2) (k:Fin 3):|(![regularizer d (extendPoint q y),
      secondRegularizer d (extendPoint q y)] j) k|≤1 := by
    fin_cases j
    · exact (hjreg q hq y hy hyY 0 k).1
    · exact (hjreg q hq y hy hyY 0 k).2.1
  have hdv (axis:Fin 4) (j:Fin 2) (k:Fin 3):
      |coordDeriv (fun p=>(![regularizer d p,secondRegularizer d p] j) k)
        (extendPoint q y) axis|≤J := by
    fin_cases j
    · exact (hjreg q hq y hy hyY axis k).2.2.1
    · exact (hjreg q hq y hy hyY axis k).2.2.2
  constructor
  · apply data_norm_bound _ _ _ _ _ C hC
    · intro i; exact ((hg q hq y hy hye i).1).trans hGC
    · intro i k; exact (hv i k).trans h1C
    · intro a i; simpa using hC
    · intro a i k; simpa using hC
    · simpa using h1C
  · change ‖mkData
      (fun i=>y^(2-beta)*gradient (U d) i.castSucc (extendPoint q y))
      (fun i k=>y^(2-beta)*(![regularizer d (extendPoint q y),secondRegularizer d (extendPoint q y)] i) k)
      (fun a i=>y^(2-beta)*coordDeriv (gradient (U d) i.castSucc) (extendPoint q y) a)
      (fun a i k=>y^(2-beta)*coordDeriv (fun p=>(![regularizer d p,secondRegularizer d p] i) k)
        (extendPoint q y) a) (y^(2-beta)*1)‖≤C
    apply data_norm_bound _ _ _ _ _ C hC
    · intro i
      rw [abs_mul,abs_of_nonneg ht]
      exact ((mul_le_mul_of_nonneg_left (hg q hq y hy hye i).1 ht).trans
        (by nlinarith)).trans hGC
    · intro i k
      rw [abs_mul,abs_of_nonneg ht]
      exact ((mul_le_mul_of_nonneg_left (hv i k) ht).trans (by nlinarith)).trans h1C
    · intro a i
      rw [abs_mul,abs_of_nonneg ht]
      calc _≤y^(2-beta)*(G*y^(beta-2)):=mul_le_mul_of_nonneg_left
             ((hg q hq y hy hye i).2.2 a) ht
           _=G:=by nlinarith [hcancel]
           _≤C:=hGC
    · intro a i k
      rw [abs_mul,abs_of_nonneg ht]
      exact ((mul_le_mul_of_nonneg_left (hdv a i k) ht).trans (by nlinarith)).trans hJC
    · simpa [abs_of_nonneg ht] using ht1.trans h1C

open KWTargetFermiResidualProfile (modulusRatio)

def leadingData (d:Data) (p:Point) : FixedData :=
  mkData (referenceTangential d (boundaryPoint p))
    ![boundaryT1 d (boundaryPoint p),boundaryT2 d (boundaryPoint p)] 0 0 1

def errorData (d:Data) (beta:ℝ) (p:Point) : FixedData :=
  mkData (fun i=>gradientError d p i.castSucc/(p 3)^(beta-1))
    (fun i k=>(modulusRatio d p-1)/(p 3)^(beta-1)*
      (![boundaryT1 d (boundaryPoint p),boundaryT2 d (boundaryPoint p)] i) k) 0 0 0

/-- Normalized actual connection-error data are uniformly bounded. The
regularizer defect is quadratic in height, while the scalar derivative error
has the strictly smaller beta-1 power. -/
theorem leading_error_data_bounds (d:Data) (hd:ValidData d) (hs:ScalarSmooth d)
    (beta:ℝ) (hb1:1<beta) (hb2:beta<2) (hj:ThinScalarJets d beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ eta≤1 ∧ ∃C:ℝ,0≤C ∧
      ∀q∈ordinaryRegion d,∀y:ℝ,0<y→y<eta→
      ‖leadingData d (extendPoint q y)‖≤C ∧
      ‖errorData d beta (extendPoint q y)‖≤C := by
  obtain ⟨eta,he,heY,he1,G,hG,hg⟩:=scalar_jet_bounds d hd hs beta hb1 hb2 hj
  obtain ⟨B,hB,href⟩:=reference_jet_bounds d hd
  obtain ⟨P,hP,hphase⟩:=KWOrdinaryReferenceBounds.phase_bounds d hd
  let C:=G+B+1/d.r1^2+1
  have hr:0<d.r1:=hd.2.1
  have hC:0≤C:=by dsimp[C]; positivity
  have hGC:G≤C:=by dsimp[C]; have := div_nonneg (show (0:ℝ)≤1 by norm_num) (sq_nonneg d.r1); linarith
  have hBC:B≤C:=by dsimp[C]; have := div_nonneg (show (0:ℝ)≤1 by norm_num) (sq_nonneg d.r1); linarith
  have h1C:1≤C:=by dsimp[C]; have := div_nonneg (show (0:ℝ)≤1 by norm_num) (sq_nonneg d.r1); linarith
  have hrC:1/d.r1^2≤C:=by dsimp[C]; linarith
  refine ⟨eta,he,heY,he1,C,hC,?_⟩
  intro q hq y hy hye
  have hyY:y≤d.Y:=(hye.trans heY).le
  have hy1:y≤1:=hye.le.trans he1
  have hproj:boundaryPoint (extendPoint q y)=q:=by ext i; fin_cases i <;> rfl
  have hv (i:Fin 2) (k:Fin 3):|(![boundaryT1 d q,boundaryT2 d q] i) k|≤1:=by
    fin_cases i
    · exact (hphase q hq y 0 k).1
    · exact (hphase q hq y 0 k).2.1
  have hp:0<y^(beta-1):=Real.rpow_pos_of_pos hy _
  have hdef:|(modulusRatio d (extendPoint q y)-1)/y^(beta-1)|≤1/d.r1^2 := by
    rw [abs_div,abs_of_pos hp]
    have hrpow:y^2≤y^(beta-1):=by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
    have hk:=(KWOrdinaryReferenceBounds.regularizer_bounds d hd).2 q hq y hy hyY |>.1
    apply (div_le_iff₀ hp).mpr
    exact hk.trans (by simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one] using
      mul_le_mul_of_nonneg_left hrpow (show 0≤1/d.r1^2 by positivity))
  constructor
  · apply data_norm_bound _ _ _ _ _ C hC
    · intro i; simpa [hproj] using ((href q hq y i).1).trans hBC
    · intro i k; simpa [hproj] using (hv i k).trans h1C
    · intro a i; simpa using hC
    · intro a i k; simpa using hC
    · simpa using h1C
  · apply data_norm_bound _ _ _ _ _ C hC
    · intro i
      change |gradientError d (extendPoint q y) i.castSucc/y^(beta-1)|≤C
      rw [abs_div,abs_of_pos hp]
      exact ((div_le_iff₀ hp).mpr (hg q hq y hy hye i).2.1).trans hGC
    · intro i k
      change |((modulusRatio d (extendPoint q y)-1)/y^(beta-1))*
        (![boundaryT1 d (boundaryPoint (extendPoint q y)),boundaryT2 d (boundaryPoint (extendPoint q y))] i) k|≤C
      rw [abs_mul,hproj]
      exact ((mul_le_mul_of_nonneg_left (hv i k) (abs_nonneg _)).trans (by simpa using hdef)).trans hrC
    · intro a i; simpa using hC
    · intro a i k; simpa using hC
    · simpa using hC

private theorem second_regularizer_phase (d:Data) (p:Point) :
    secondRegularizer d p=modulusRatio d p • boundaryT2 d (boundaryPoint p) := by
  ext k
  have h:=KWRegularizerFieldBounds.regularizer_phase d p
  fin_cases k
  · simp [secondRegularizer,boundaryT2,M2,Pi.smul_apply]
  · have he:=congrArg (fun v:Vec=>v 2) h
    simpa [secondRegularizer,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply,smul_eq_mul,
      neg_mul,mul_neg] using congrArg Neg.neg he
  · have he:=congrArg (fun v:Vec=>v 1) h
    simpa [secondRegularizer,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply,smul_eq_mul] using he

private theorem value_data_difference (d:Data) (beta:ℝ) (p:Point) (hp:0<p 3) :
    valueData d p-leadingData d p=(p 3)^(beta-1) • errorData d beta p := by
  have hn:(p 3)^(beta-1)≠0:=ne_of_gt (Real.rpow_pos_of_pos hp _)
  apply Prod.ext
  · ext i
    change gradient (U d) i.castSucc p-referenceTangential d (boundaryPoint p) i=
      (p 3)^(beta-1)*(gradientError d p i.castSucc/(p 3)^(beta-1))
    rw [mul_div_cancel₀ _ hn]
    fin_cases i <;> rfl
  · apply Prod.ext
    · ext i k
      fin_cases i
      · change regularizer d p k-boundaryT1 d (boundaryPoint p) k=
          (p 3)^(beta-1)*((modulusRatio d p-1)/(p 3)^(beta-1)*boundaryT1 d (boundaryPoint p) k)
        rw [KWRegularizerFieldBounds.regularizer_phase]
        simp only [Pi.smul_apply,smul_eq_mul]
        field_simp [hn]
        ring
      · change secondRegularizer d p k-boundaryT2 d (boundaryPoint p) k=
          (p 3)^(beta-1)*((modulusRatio d p-1)/(p 3)^(beta-1)*boundaryT2 d (boundaryPoint p) k)
        rw [second_regularizer_phase]
        simp only [Pi.smul_apply,smul_eq_mul]
        field_simp [hn]
        ring
    · simp [valueData,leadingData,errorData,mkData]

private theorem evalA_sub (G:Geometry) (S H:FixedData) :
    KWConnectionGeometryPolynomial.evalA G (S-H)=
      KWConnectionGeometryPolynomial.evalA G S-KWConnectionGeometryPolynomial.evalA G H := by
  ext i k
  simp [KWConnectionGeometryPolynomial.evalA,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

/-- Exact normalization of the actual connection remainder. -/
theorem error_polynomial (d:Data) (s:Amplitude) (hg:ValidGeometry d s)
    (beta:ℝ) (p:Point) (hp:0<p 3) :
    connectionCoefficients d s p-
      KWConnectionGeometryPolynomial.evalA (geometryJet d s p) (leadingData d p)=
      (p 3)^(beta-1) • KWConnectionGeometryPolynomial.evalA (geometryJet d s p) (errorData d beta p) := by
  rw [←connection_polynomial d s hg p,←evalA_sub,value_data_difference d beta p hp,
    KWConnectionGeometryPolynomial.evalA_smul]

/-- The bounded leading-data polynomial is the actual leading connection
used in the pole-cancellation and actual-source identities. -/
theorem leading_polynomial (d:Data) (s:Amplitude) (hg:ValidGeometry d s) (p:Point) :
    KWConnectionGeometryPolynomial.evalA (geometryJet d s p) (leadingData d p)=
      KWActualLeadingSource.leadingConnection d s p := by
  ext i k
  rw [KWActualLeadingSource.leading_connection_formula]
  simp [KWConnectionGeometryPolynomial.evalA,leadingData,mkData,
    KWConnectionGeometryPolynomial.direction_actual d s hg,
    KWConnectionGeometryPolynomial.spin_actual]

private theorem field_coordinate_fderiv (A : KWTargetPerturbation.Field) (p : Point)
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

private theorem directional_fderiv (A : KWTargetPerturbation.Field) (p : Point)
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
  rw [map_smul,field_coordinate_fderiv A p hA J hJ]

open KWActualSourceTransport (directionalJets)

/-- The connection polynomial is the actual Frechet directional jet. -/
theorem actual_connection_jet_polynomial (d:Data) (hd:ValidData d) (hs:ScalarSmooth d)
    (s:Amplitude) (hg:ValidGeometry d s) (p:Point) (hp:p∈halfSpace)
    (hf:DifferentiableAt ℝ (coefficients d s) p) :
    KWConnectionGeometryPolynomial.evalDirectionalJet (geometryJet d s p) (fixedData d p)=
      directionalJets d s (connectionCoefficients d s) p := by
  have hA:= (collar_reads_differentiableAt d hd hs s hg p hp).1
  rw [connection_frame_read] at hA
  rw [connection_jet_polynomial d hd hs s hg p hp hf]
  ext a i k
  rw [directionalJets,directional_fderiv _ p hA (connectionJet d s p)
    (connection_coefficient_jets d hd hs s hg p hp)]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro axis _
  rw [coordDeriv_eq (connection_coefficient_jets d hd hs s hg p hp axis i k)]

/-- Actual leading connection, normalized actual connection remainder, and
normalized full directional connection derivative. -/
def connectionBundle (d:Data) (s:Amplitude) (beta:ℝ) (p:Point) :=
  (KWActualLeadingSource.leadingConnection d s p,
   (p 3)^(1-beta) • KWActualLeadingSource.connectionRemainder d s p,
   (p 3)^(2-beta) • directionalJets d s (connectionCoefficients d s) p)

private theorem bundle_polynomial (d:Data) (hd:ValidData d) (hs:ScalarSmooth d)
    (s:Amplitude) (hg:ValidGeometry d s) (beta:ℝ) (p:Point) (hp:p∈halfSpace)
    (hf:DifferentiableAt ℝ (coefficients d s) p) :
    connectionBundle d s beta p=
      (KWConnectionGeometryPolynomial.evalA (geometryJet d s p) (leadingData d p),
       KWConnectionGeometryPolynomial.evalA (geometryJet d s p) (errorData d beta p),
       KWConnectionGeometryPolynomial.evalDirectionalJet (geometryJet d s p)
         ((p 3)^(2-beta) • fixedData d p)) := by
  have hy:0<p 3:=hp
  have he:(p 3)^(1-beta)*(p 3)^(beta-1)=1:=by
    rw [←Real.rpow_add hy]; ring_nf; exact Real.rpow_zero _
  apply Prod.ext
  · exact (leading_polynomial d s hg p).symm
  · apply Prod.ext
    · change (p 3)^(1-beta) • (connectionCoefficients d s p-
        KWActualLeadingSource.leadingConnection d s p)=_
      rw [←leading_polynomial d s hg p,error_polynomial d s hg beta p hy,
        smul_smul,he,one_smul]
    · rw [KWConnectionGeometryPolynomial.evalDirectionalJet_smul,
        actual_connection_jet_polynomial d hd hs s hg p hp hf]
      rfl

/-- Uniform actual connection bounds and linear bend differences on the
entire thin ordinary transition. All geometry and scalar data bounds are
derived from the named inputs; no source estimate is a hypothesis. -/
theorem connection_bounds (d:Data) (hd:ValidData d) (hs:ScalarSmooth d)
    (beta:ℝ) (hb1:1<beta) (hb2:beta<2) (hj:ThinScalarJets d beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ ∃rho:ℝ,0<rho ∧ ∃C:ℝ,0≤C ∧
      ∀s:Amplitude, amplitudeSize s<rho → ∀q∈ordinaryRegion d,
      ∀y:ℝ,0<y→y<eta→
      ‖connectionBundle d s beta (extendPoint q y)‖≤C ∧
      ‖connectionBundle d s beta (extendPoint q y)-connectionBundle d 0 beta (extendPoint q y)‖
        ≤C*amplitudeSize s := by
  obtain ⟨e1,he1,he1Y,_,M1,hM1,hfixed⟩:=fixed_data_bounds d hd hs beta hb1 hb2 hj
  obtain ⟨e2,he2,he2Y,_,M2,hM2,hleading⟩:=leading_error_data_bounds d hd hs beta hb1 hb2 hj
  obtain ⟨R,hR,r1,hr1,hgeometry⟩:=ordinary_geometry_bounds d hd
  obtain ⟨r2,hr2,hvalid⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨r3,hr3,hsmooth⟩:=small_joint_coefficients d hd
  obtain ⟨B,hB,hpoly⟩:=KWConnectionGeometryPolynomial.polynomial_package R (max M1 M2)
  let rho:=min r1 (min r2 r3)
  let C:=B*(1+R)
  have hC:0≤C:=by dsimp[C]; positivity
  have hBC:B≤C:=by dsimp[C]; nlinarith
  have hBRC:B*R≤C:=by dsimp[C]; nlinarith
  refine ⟨min e1 e2,lt_min he1 he2,(min_le_left _ _).trans_lt he1Y,
    rho,lt_min hr1 (lt_min hr2 hr3),C,hC,?_⟩
  intro s hsmall q hq y hy hye
  have h1:amplitudeSize s<r1:=hsmall.trans_le (min_le_left _ _)
  have h2:amplitudeSize s<r2:=hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3:amplitudeSize s<r3:=hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hz1:amplitudeSize (0:Amplitude)<r1:=by simpa [amplitudeSize] using hr1
  have hz2:amplitudeSize (0:Amplitude)<r2:=by simpa [amplitudeSize] using hr2
  have hz3:amplitudeSize (0:Amplitude)<r3:=by simpa [amplitudeSize] using hr3
  have hp:extendPoint q y∈halfSpace:=hy
  have hyY:y≤d.Y:=(hye.trans ((min_le_left _ _).trans_lt he1Y)).le
  have hg:=hgeometry s h1 q hq y hy.le hyY
  have hg0:=(hgeometry 0 hz1 q hq y hy.le hyY).1
  have hdiff (a:Amplitude) (ha:amplitudeSize a<r3):
      DifferentiableAt ℝ (coefficients d a) (extendPoint q y) :=
    ((hsmooth a ha (extendPoint q y)).comp (extendPoint q y)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  rw [bundle_polynomial d hd hs s (hvalid s h2).1 beta _ hp (hdiff s h3),
    bundle_polynomial d hd hs 0 (hvalid 0 hz2).1 beta _ hp (hdiff 0 hz3)]
  have hf:‖y^(2-beta) • fixedData d (extendPoint q y)‖≤max M1 M2:=
    ((hfixed q hq y hy (hye.trans_le (min_le_left _ _))).2).trans (le_max_left _ _)
  have hl:‖leadingData d (extendPoint q y)‖≤max M1 M2:=
    ((hleading q hq y hy (hye.trans_le (min_le_right _ _))).1).trans (le_max_right _ _)
  have ha:‖errorData d beta (extendPoint q y)‖≤max M1 M2:=
    ((hleading q hq y hy (hye.trans_le (min_le_right _ _))).2).trans (le_max_right _ _)
  have pl:=hpoly _ hl _ hg.1
  have pa:=hpoly _ ha _ hg.1
  have pf:=hpoly _ hf _ hg.1
  constructor
  · exact norm_prod_le_iff.mpr ⟨pl.1.trans hBC,norm_prod_le_iff.mpr
      ⟨pa.1.trans hBC,pf.2.1.trans hBC⟩⟩
  · have hamp:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
    have hsub (x:ℝ) (hx:x≤B*‖geometryJet d s (extendPoint q y)-geometryJet d 0 (extendPoint q y)‖):
        x≤C*amplitudeSize s :=
      hx.trans ((mul_le_mul_of_nonneg_left hg.2 hB).trans (by
        nlinarith))
    exact norm_prod_le_iff.mpr ⟨hsub _ (pl.2.2 _ hg0).1,norm_prod_le_iff.mpr
      ⟨hsub _ (pa.2.2 _ hg0).1,hsub _ (pf.2.2 _ hg0).2⟩⟩

end KWActualConnectionBounds