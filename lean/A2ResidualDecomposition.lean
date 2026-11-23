import A1ActualCoefficients
import QuadraticEnergy
import JointApproximation
import A2AlignedQuadratic

/-! Exact nonlinear decomposition of the actual eight-row correction
residual. Canonical derivatives are differentiated, not supplied as jets. -/
noncomputable section
namespace KWA2ResidualDecomposition
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWOperatorConjugation KWTargetSource
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1Operator
open KWA1PullbackJets KWQuadraticEnergy KWA2QuadraticAlgebra
open KWRegularityImports KWMinimumTarget KWA2CoreSobolev
open KWA2AlignedQuadratic KWA1LocalRows KWA1JetCoefficients
open scoped ContDiff

private theorem derivatives_add (A B:KWTargetPerturbation.Field) (p:Point)
    (hA:DifferentiableAt ℝ A p) (hB:DifferentiableAt ℝ B p) :
    derivatives (A+B) p=derivatives A p+derivatives B p := by
  funext axis
  rw [←fderiv_coordinate (A+B) p (hA.add hB)]
  change (fderiv ℝ (fun q=>A q+B q) p) (coordinateVector axis)=_
  rw [fderiv_add hA hB]
  simp only [ContinuousLinearMap.add_apply,fderiv_coordinate A p hA,
    fderiv_coordinate B p hB,Pi.add_apply]

/-- Exact physical affine correction formula, including the unchanged
linear gauge row and zero quadratic gauge contribution. -/
theorem physical_decomposition (background v:Correction) (p:Point)
    (hA:DifferentiableAt ℝ background.1 p) (hP:DifferentiableAt ℝ background.2 p)
    (ha:DifferentiableAt ℝ v.1 p) (hb:DifferentiableAt ℝ v.2 p) :
    augmentedSource background v p=augmentedSource background 0 p+
      physicalLinear background v p+quadraticOutput v p := by
  have hda:=derivatives_add background.1 v.1 p hA ha
  have hdb:=derivatives_add background.2 v.2 p hP hb
  have hQ (i j:Fin 4):kwRow (background.1 p+v.1 p) (background.2 p+v.2 p)
      (derivatives background.1 p+derivatives v.1 p)
      (derivatives background.2 p+derivatives v.2 p) i j=
      kwRow (background.1 p) (background.2 p) (derivatives background.1 p)
        (derivatives background.2 p) i j+
      linearQ (background.1 p) (background.2 p) (v.1 p) (v.2 p)
        (derivatives v.1 p) (derivatives v.2 p) i j+
      kwRow (v.1 p) (v.2 p) 0 0 i j:=by
    simpa only [one_smul,one_mul] using kwRow_expansion
      (background.1 p) (background.2 p) (v.1 p) (v.2 p)
      (derivatives background.1 p) (derivatives background.2 p)
      (derivatives v.1 p) (derivatives v.2 p) 1 i j
  have hG:=codivergence_expansion (background.1 p) (background.2 p)
    (v.1 p) (v.2 p) (derivatives background.2 p) (derivatives v.2 p) 1
  rw [augmented_zero]
  funext r
  fin_cases r <;>
    simp only [augmentedSource,zeroGauge,appendGauge,source,addCorrection,
      physicalLinear,quadraticOutput,quadratic,correctionValue,
      Prod.fst_add,Prod.snd_add,Pi.add_apply,hda,hdb,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  · exact hQ 0 1
  · exact hQ 0 2
  · exact hQ 0 3
  · exact hQ 1 2
  · exact hQ 1 3
  · exact hQ 2 3
  · simpa only [one_smul,one_mul] using hG
  · change gaugeRow background v p=(0:Vec)+gaugeS
      (background.1 p) (background.2 p) (v.1 p) (v.2 p) (derivatives v.1 p)+0
    simp only [zero_add,add_zero]
    rfl

private theorem pullback_smooth (H:Point→Point)
    (hH:ContDiff ℝ (∞:WithTop ℕ∞) H) (A:KWTargetPerturbation.Field)
    (hA:ContDiff ℝ (∞:WithTop ℕ∞) A) :
    ContDiff ℝ (∞:WithTop ℕ∞) (oneFormPullback H A) := by
  apply contDiff_pi.mpr; intro i
  apply contDiff_pi.mpr; intro k
  change ContDiff ℝ (∞:WithTop ℕ∞)
    (fun p=>∑j:Fin 4,jacobian H p j i*A (H p) j k)
  apply ContDiff.sum; intro j _
  exact ((contDiff_pi.mp (contDiff_pi.mp (jacobian_smooth H hH) j)) i).mul
    (((contDiff_pi.mp (contDiff_pi.mp hA j)) k).comp hH)

private theorem inverse_zero (d:Data) (s:Amplitude) : inverseCorrection d s 0=0 := by
  apply Prod.ext <;> ext p i k <;>
    simp [inverseCorrection,correctionPullback,oneFormPullback]

/-- Actual aligned, weighted formula at any point where the background is
differentiable. The correction is a genuine smooth compact interior core. -/
theorem aligned_decomposition (d:Data) (nu:ℝ) (s:Amplitude) (hg:ValidGeometry d s)
    (u:Correction) (hu:Core u) (p:Point)
    (hB:DifferentiableAt ℝ (correctionValue (approximation d s)) (alignment d s p)) :
    residual d nu s u p=residual d nu s 0 p+
      weightedOutput nu (alignedLinear d s u) p+
      weightedOutput nu (alignedQuadratic d s u) p := by
  have hH:ContDiff ℝ (∞:WithTop ℕ∞) (Function.invFun (alignment d s)):=hg.2.2.2.2.2.1
  have ha:ContDiff ℝ (∞:WithTop ℕ∞) (inverseCorrection d s u).1:=
    pullback_smooth _ hH u.1 hu.1.fst
  have hb:ContDiff ℝ (∞:WithTop ℕ∞) (inverseCorrection d s u).2:=
    pullback_smooth _ hH u.2 hu.1.snd
  have he:=physical_decomposition (approximation d s) (inverseCorrection d s u)
    (alignment d s p) hB.fst hB.snd
    (ha.differentiable (by simp) _) (hb.differentiable (by simp) _)
  change (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (augmentedSource (approximation d s) (inverseCorrection d s u) (alignment d s p)) =
    (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (augmentedSource (approximation d s) (inverseCorrection d s 0) (alignment d s p)) +
    (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (physicalLinear (approximation d s) (inverseCorrection d s u) (alignment d s p)) +
    (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (quadraticOutput (inverseCorrection d s u) (alignment d s p))
  rw [he,inverse_zero,map_add,map_add,smul_add,smul_add]

/-- One positive radius works before all core corrections and interior
points. Background regularity is derived from ValidData and ScalarSmooth. -/
theorem small_core_decomposition (d:Data) (hd:ValidData d) (hs:ScalarSmooth d) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho → ∀nu:ℝ,
      ∀u:Correction,Core u → ∀p:Point,p∈halfSpace →
        residual d nu s u p=residual d nu s 0 p+
          weightedOutput nu (alignedLinear d s u) p+
          weightedOutput nu (alignedQuadratic d s u) p := by
  obtain ⟨ra,hra,ha⟩:=KWTargetJointApproximation.small_joint_approximation d hd hs
  obtain ⟨rg,hrg,hg⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min ra rg,lt_min hra hrg,?_⟩
  intro s hsmall nu u hu p hp
  have hsa:amplitudeSize s<ra:=hsmall.trans_le (min_le_left _ _)
  have hsg:amplitudeSize s<rg:=hsmall.trans_le (min_le_right _ _)
  have hfp:alignment d s p∈halfSpace:=by simpa only [halfSpace,Set.mem_setOf_eq,alignment_height] using hp
  have hh:=ha s hsa (alignment d s p) hfp
  have hb:ContDiffAt ℝ (∞:WithTop ℕ∞) (correctionValue (approximation d s)) (alignment d s p):=
    hh.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  exact aligned_decomposition d nu s (hg s hsg).1 u hu p
    (hb.differentiableAt (by simp))

end KWA2ResidualDecomposition
