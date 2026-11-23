import FermiRotationDerivatives
import FermiCoefficientRegularity
import FermiCorePullback
import FermiRealizedResidual
import FermiSourceNorm
noncomputable section
namespace KWTargetFermiPhysicalJets
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWStaticKWAlgebra
open KWStaticKWDerivatives (coordDeriv HasCoordDeriv)
open KWStaticKWReconstruction (derivatives)
open KWTargetFermiCoreGeometry
open KWTargetFermiCoreFields KWTargetFermiSourceTransport KWTargetFermiSourceNorm
open KWTargetFermiCurvature KWTargetFermiRealizedResidual
open Set Filter
open scoped Topology ContDiff

private theorem fderiv_coordinate (A : Field) (p : Point) (hA : DifferentiableAt ℝ A p)
    (axis : Fin 4) :
    fderiv ℝ A p (coordinateVector axis)=derivatives A p axis := by
  have hp : HasDerivAt (fun t:ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk : k=axis
    · subst k; simpa [coordinateVector] using hasDerivAt_id (p axis)
    · simpa [Function.update_of_ne hk,coordinateVector,Pi.single_eq_of_ne hk] using hasDerivAt_const (p axis) (p k)
  have hA' : HasFDerivAt A (fderiv ℝ A p) (Function.update p axis (p axis)) := by simpa using hA.hasFDerivAt
  have hh := hA'.comp_hasDerivAt (p axis) hp
  ext i k
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hh i) k).deriv).symm

private theorem linear_expansion (L : Point →L[ℝ] Fields) (v : Point) :
    L v = ∑ i:Fin 4, v i • L (coordinateVector i) := by
  have he : v=∑i:Fin 4,v i • coordinateVector i := by
    ext k; simp [coordinateVector,Pi.single_apply,Finset.sum_apply,Pi.smul_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul]


private def rotateAt (v b : Point → ℝ) (C : Field) : Field :=
  fun q => rotateField (v q) (b q) (C q)

private theorem rotate_differentiable (v b : Point → ℝ) (C : Field) (p : Point)
    (hv : DifferentiableAt ℝ v p) (hb : DifferentiableAt ℝ b p)
    (hC : DifferentiableAt ℝ C p) : DifferentiableAt ℝ (rotateAt v b C) p := by
  apply differentiableAt_pi.mpr
  intro i
  have hCi (i : Fin 4) : DifferentiableAt ℝ (fun q=>C q i) p :=
    differentiableAt_pi.mp hC i
  fin_cases i
  · exact (hv.smul (hCi 0)).sub (hb.smul (hCi 2))
  · exact hCi 1
  · exact (hb.smul (hCi 0)).add (hv.smul (hCi 2))
  · exact hCi 3

private theorem physical_neighborhood (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) (B R : Field)
    (he : ∀q, boundaryPoint q∈core d j → B (collarMap d s q)=R q) :
    B =ᶠ[𝓝 (collarMap d s p)] (fun x=>R (Function.invFun (collarMap d s) x)) := by
  have hv : Function.invFun (collarMap d s) (collarMap d s p)=p :=
    Function.leftInverse_invFun hg.1.injective p
  have hc : Continuous (boundaryPoint : Point→BoundaryPoint) := by
    apply continuous_pi; intro i; fin_cases i <;> exact continuous_apply _
  have hopen := (core_open d j).preimage hc
  have hloc : ∀ᶠ q in 𝓝 p, B (collarMap d s q)=R q :=
    (show ∀ᶠ q in 𝓝 p, boundaryPoint q∈core d j from hopen.mem_nhds hp).mono (fun q hq=>he q hq)
  have hi := hg.2.2.2.1.continuous.continuousAt (x:=collarMap d s p)
  have ht : Tendsto (Function.invFun (collarMap d s)) (𝓝 (collarMap d s p)) (𝓝 p) := by
    simpa [hv] using hi.tendsto
  exact (ht.eventually hloc).mono (fun x hx=>by
    simpa [Function.rightInverse_invFun hg.1.surjective x] using hx)

private theorem actual_differentiable (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) (B R : Field)
    (he : ∀q, boundaryPoint q∈core d j → B (collarMap d s q)=R q)
    (hR : DifferentiableAt ℝ R p) : DifferentiableAt ℝ B (collarMap d s p) := by
  have hloc := physical_neighborhood d s hg j p hp B R he
  have hv : Function.invFun (collarMap d s) (collarMap d s p)=p :=
    Function.leftInverse_invFun hg.1.injective p
  have hR' : DifferentiableAt ℝ R (Function.invFun (collarMap d s) (collarMap d s p)) := by simpa [hv] using hR
  exact (hR'.comp _ (hg.2.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) _)).congr_of_eventuallyEq hloc


private theorem chain_directions (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) (B R : Field)
    (he : ∀q, boundaryPoint q∈core d j → B (collarMap d s q)=R q)
    (hR : DifferentiableAt ℝ R p) (axis : Fin 4) :
    derivatives R p axis = ∑ i:Fin 4,
      (fderiv ℝ (collarMap d s) p (coordinateVector axis)) i •
        derivatives B (collarMap d s p) i := by
  have hB := actual_differentiable d s hg j p hp B R he hR
  have hc : Continuous (boundaryPoint : Point→BoundaryPoint) := by
    apply continuous_pi; intro i; fin_cases i <;> exact continuous_apply _
  have hloc : (B ∘ collarMap d s) =ᶠ[𝓝 p] R :=
    (show ∀ᶠ q in 𝓝 p, boundaryPoint q∈core d j from
      ((core_open d j).preimage hc).mem_nhds hp).mono (fun q hq=>he q hq)
  have hh := (hB.hasFDerivAt.comp p
    (hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt).fderiv
  rw [hloc.fderiv_eq] at hh
  rw [←fderiv_coordinate R p hR axis,hh]
  change fderiv ℝ B (collarMap d s p) (fderiv ℝ (collarMap d s) p (coordinateVector axis))=_
  rw [linear_expansion]
  simp_rw [fderiv_coordinate B (collarMap d s p) hB]


private theorem coordinate_witness (C : Field) (p : Point) (hC : DifferentiableAt ℝ C p)
    (axis : Fin 4) : HasDerivAt (fun t=>C (Function.update p axis t)) (derivatives C p axis) (p axis) := by
  have hp : HasDerivAt (fun t:ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk : k=axis
    · subst k; simpa [coordinateVector] using hasDerivAt_id (p axis)
    · simpa [Function.update_of_ne hk,coordinateVector,Pi.single_eq_of_ne hk] using hasDerivAt_const (p axis) (p k)
  have hC' : HasFDerivAt C (fderiv ℝ C p) (Function.update p axis (p axis)) := by simpa using hC.hasFDerivAt
  simpa [fderiv_coordinate C p hC axis] using hC'.comp_hasDerivAt (p axis) hp

private theorem rotation_derivatives (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0)
    (C : Field) (hC : DifferentiableAt ℝ C p) (axis : Fin 4) :
    derivatives (rotateAt (cosine d s j) (sine d s j) C) p axis =
      rotateField (cosine d s j p) (sine d s j p)
        (derivatives C p axis + (if axis=0 then factor d s j p*coefficient d s j p else 0) • spinField (C p)) := by
  obtain ⟨hv,hb⟩ := KWTargetFermiRotationDerivatives.rotation_has_coord_derivatives d hd s j p hn axis
  have hc := coordinate_witness C p hC axis
  have hci (i : Fin 4) := hasDerivAt_pi.mp hc i
  have hr0 := (hv.smul (hci 0)).sub (hb.smul (hci 2))
  have hr2 := (hb.smul (hci 0)).add (hv.smul (hci 2))
  ext i k
  fin_cases i
  · have he := (hasDerivAt_pi.mp hr0 k).deriv
    change coordDeriv (fun q=>cosine d s j q*C q 0 k-sine d s j q*C q 2 k) p axis=_ at he
    change coordDeriv (fun q=>cosine d s j q*C q 0 k-sine d s j q*C q 2 k) p axis=_
    rw [he]
    by_cases hz : axis=0
    · simp [rotateField,spinField,hz,Pi.smul_apply,Pi.add_apply,KWStaticKWDerivatives.slice]; ring
    · simp [rotateField,spinField,hz,Pi.smul_apply,Pi.add_apply,KWStaticKWDerivatives.slice]
  · by_cases hz : axis=0 <;> simp [rotateAt,rotateField,spinField,derivatives,Pi.smul_apply,Pi.add_apply,hz]
  · have he := (hasDerivAt_pi.mp hr2 k).deriv
    change coordDeriv (fun q=>sine d s j q*C q 0 k+cosine d s j q*C q 2 k) p axis=_ at he
    change coordDeriv (fun q=>sine d s j q*C q 0 k+cosine d s j q*C q 2 k) p axis=_
    rw [he]
    by_cases hz : axis=0
    · simp [rotateField,spinField,hz,Pi.smul_apply,Pi.add_apply,KWStaticKWDerivatives.slice]; ring
    · simp [rotateField,spinField,hz,Pi.smul_apply,Pi.add_apply,KWStaticKWDerivatives.slice]
  · by_cases hz : axis=0 <;> simp [rotateAt,rotateField,spinField,derivatives,Pi.smul_apply,Pi.add_apply,hz]


private theorem solve_directions (v b H c : ℝ) (A : Fields) (D E : Jets)
    (hH : H≠0) (hu : v^2+b^2=1)
    (h0 : rotateField v b (D 0+(H*c) • spinField A)=H • (v • E 0+b • E 2))
    (h1 : rotateField v b (D 1)=E 1)
    (h2 : rotateField v b (D 2)=(-b) • E 0+v • E 2)
    (h3 : rotateField v b (D 3)=E 3) :
    E=rotateJets v b c A (fun axis=>if axis=0 then H⁻¹ • D axis else D axis) := by
  have he0 : E 0=(v/H) • rotateField v b (D 0+(H*c) • spinField A)-b • rotateField v b (D 2) := by
    ext i k
    have hh0 := congrFun (congrFun h0 i) k
    have hh2 := congrFun (congrFun h2 i) k
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hh0 hh2 ⊢
    simp only [Pi.sub_apply]
    field_simp [hH]
    linear_combination -v*hh0+H*b*hh2-H*(E 0 i k)*hu
  have he2 : E 2=(b/H) • rotateField v b (D 0+(H*c) • spinField A)+v • rotateField v b (D 2) := by
    ext i k
    have hh0 := congrFun (congrFun h0 i) k
    have hh2 := congrFun (congrFun h2 i) k
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hh0 hh2 ⊢
    field_simp [hH]
    linear_combination -b*hh0-H*v*hh2-H*(E 2 i k)*hu
  ext axis i k
  fin_cases axis
  · change E 0 i k=_
    rw [he0]
    fin_cases i <;> simp [rotateJets,rotateField,spinField,Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
    all_goals field_simp [hH] <;> ring_nf
    all_goals simp
  · simpa [rotateJets] using congrFun (congrFun h1.symm i) k
  · change E 2 i k=_
    rw [he2]
    fin_cases i <;> simp [rotateJets,rotateField,spinField,Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
    all_goals field_simp [hH] <;> ring_nf
    all_goals simp
  · simpa [rotateJets] using congrFun (congrFun h3.symm i) k


private theorem transport (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j)
    (B C : Field) (hC : DifferentiableAt ℝ C p)
    (he : ∀q, boundaryPoint q∈core d j → B (collarMap d s q)=rotateField (cosine d s j q) (sine d s j q) (C q)) :
    derivatives B (collarMap d s p)=rotateJets (cosine d s j p) (sine d s j p)
      (coefficient d s j p) (C p) (frameJets (factor d s j p) C p) := by
  have hn := core_denominator d hd s hg j p hp
  obtain ⟨hv,hb⟩ := KWTargetFermiRotationDerivatives.rotation_smooth d hd s j
  have hR := rotate_differentiable (cosine d s j) (sine d s j) C p
    (hv.differentiable (WithTop.coe_le_coe.mpr le_top) p)
    (hb.differentiable (WithTop.coe_le_coe.mpr le_top) p) hC
  have hchain (axis : Fin 4) := chain_directions d s hg j p hp B
    (rotateAt (cosine d s j) (sine d s j) C) he hR axis
  have hr := rotation_derivatives d hd s j p hn C hC
  have hcols := KWTargetFermiCorePullback.collar_columns d hd s hg j p hp
  have hcol (i : Fin 4) := congrFun hcols i
  have hh (axis : Fin 4) := (hr axis).symm.trans (hchain axis)
  have hH := factor_ne_zero d s j p hn
  have hs := fermi_rotation_unit d s j p
  have hf : frameJets (factor d s j p) C p =
      (fun axis=>if axis=0 then (factor d s j p)⁻¹ • derivatives C p axis else derivatives C p axis) := by
    ext axis i k; by_cases hz : axis=0 <;> simp [frameJets,KWTargetFermiScalarJets.frameDerivative,derivatives,hz,Pi.smul_apply]
  rw [hf]
  apply solve_directions _ _ _ _ _ _ _ hH hs
  · have h := hh 0
    simp only [if_pos rfl,hcol,Fin.sum_univ_four] at h
    convert h using 1
    ext i k
    simp [factor,tangentFactor,cosine,sine,boundaryPoint,Pi.smul_apply,Pi.add_apply]
    have ha : alpha d s j (p 0)≠0 := by unfold alpha; positivity
    field_simp [ha]; ring
  · have h := hh 1
    simp only [hcol] at h
    simpa [Fin.sum_univ_four,coordinateVector,Pi.single_apply] using h
  · simpa [hcol,Fin.sum_univ_four,extendPoint,normal,cosine,sine,Pi.smul_apply,
      KWTargetFermiCoreGeometry.slope,div_eq_mul_inv,neg_mul,mul_comm] using hh 2
  · have h := hh 3
    simp only [hcol] at h
    simpa [Fin.sum_univ_four,coordinateVector,Pi.single_apply] using h


/-- Actual physical Cartesian jets, derived through the actual inverse chart.
No physical differentiability or derivative-array identity is supplied. -/
theorem physical_jets (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2) (p : Point)
    (hheight : p∈halfSpace) (hp : boundaryPoint p∈core d j) :
    derivatives (physicalCollar d s).1 (collarMap d s p)=
      rotateJets (cosine d s j p) (sine d s j p) (coefficient d s j p)
        (coreConnection d s j p) (frameJets (factor d s j p) (coreConnection d s j) p) ∧
    derivatives (physicalCollar d s).2 (collarMap d s p)=
      rotateJets (cosine d s j p) (sine d s j p) (coefficient d s j p)
        ((staticBackground d).2 p) (frameJets (factor d s j p) (staticBackground d).2 p) := by
  have hn := core_denominator d hd s hg j p hp
  have hA := (KWTargetFermiCoefficientRegularity.coreConnection_c1_at d hd hs s j p hheight hn).differentiableAt (by norm_num)
  have hPhi := (KWTargetFermiCoefficientRegularity.staticHiggs_c1_at d hs p hheight).differentiableAt (by norm_num)
  constructor
  · apply transport d hd s hg j p hp _ _ hA
    intro q hq
    exact (KWTargetFermiCorePullback.physical_fields d hd s hg j q hq).1
  · apply transport d hd s hg j p hp _ _ hPhi
    intro q hq
    exact (KWTargetFermiCorePullback.physical_fields d hd s hg j q hq).2

end KWTargetFermiPhysicalJets
