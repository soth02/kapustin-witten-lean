import A3ActualSourceHolderPolynomial
import A3ActualBackgroundHolderGeometry
import A3ActualBackgroundHolderRatio
import A3ScalarHolderAssembly
import A3HolderWeight
import ActualConnectionBounds

noncomputable section
namespace KWA3ActualSourceHolderScalarJets
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryTrace KWTargetOrdinaryBound KWTargetScalarResidualInput
open KWStaticKWReconstruction KWStaticKWAlgebra
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice timeSpatial coordDeriv_eq)
open KWA3HolderSpace KWA3HolderWeight KWA3ActualSourceHolderPolynomial
open KWA3ActualBackgroundHolderGeometry KWA3ActualBackgroundHolderRatio KWA3InitialHolderData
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

theorem reference_value_holder (d : Data) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) (eta : ℝ) (he : eta≤1) :
    WeightedHolderOn (heightWindow K eta) 0 (1/3)
      (fun p=>referenceTangential d (boundaryPoint p)) := by
  have hs : ContDiffOn ℝ 1 (fun p=>referenceTangential d (boundaryPoint p)) (ordinaryCylinder d) := by
    intro p hp
    apply contDiffWithinAt_pi.mpr
    intro i
    exact ((reference_gradient_smooth d p hp i).of_le (by norm_num)).contDiffWithinAt
  exact compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K)
    (heightWindow K eta) _ (ordinaryCylinder_open d) (closedHeightWindow_compact K hK)
    (fun p hp=>ho hp.1) hs (heightWindow_subset_closed K eta he)
    (heightWindow_height K eta he) (1/3) (by norm_num) (by norm_num)
/-- The reference first jet is a smooth ordinary coefficient including
height zero. Compact sets need not be convex or fit inside one root-free box. -/
theorem reference_jet_holder (d : Data) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) (eta : ℝ) (he : eta≤1)
    (i : Fin 2) (axis : Fin 4) :
    WeightedHolderOn (heightWindow K eta) 0 (1/3)
      (fun p=>coordDeriv (fun q=>referenceTangential d (boundaryPoint q) i) p axis) := by
  let f : Point→ℝ := fun p=>referenceTangential d (boundaryPoint p) i
  let g : Point→ℝ := fun p=>fderiv ℝ f p (Pi.single axis 1)
  have hs : ContDiffOn ℝ 1 g (ordinaryCylinder d) := by
    intro p hp
    have h := reference_gradient_smooth d p hp i
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
      h.fderiv_right (by norm_num; exact WithTop.coe_le_coe.mpr le_top)
    exact (hdf.clm_apply contDiffAt_const).contDiffWithinAt
  have h := compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K)
    (heightWindow K eta) g (ordinaryCylinder_open d) (closedHeightWindow_compact K hK)
    (fun p hp=>ho hp.1) hs (heightWindow_subset_closed K eta he)
    (heightWindow_height K eta he) (1/3) (by norm_num) (by norm_num)
  apply weightedHolder_congr _ h
  intro p hp
  exact (coordinate_fderiv ((reference_gradient_smooth d p (ho hp.1) i).differentiableAt
    (by norm_num)) axis).symm

/-- A genuine new scalar-jet supplier: canonical first derivatives of the
tangential scalar gradient have order beta-2 Holder regularity, derived from
the imported scalar background and the explicit scalar Schauder input. The
reference part is proved smooth; no derivative array or Holder conclusion
is a premise. -/
theorem compact_tangential_derivative_holder (d : Data) (beta : ℝ)
    (hb : 0≤beta) (hb2 : beta<2) (hI : KWPackagedScalarImport.I0 d beta)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) :
    ∃eta:ℝ,0<eta ∧ eta≤1 ∧
      WeightedHolderOn (heightWindow K eta) (beta-2) (1/3)
        (fun p=>fun axis:Fin 4=>fun i:Fin 2=>coordDeriv (gradient (U d) i.castSucc) p axis) := by
  obtain ⟨eta,heta,heta1,hh⟩ :=
    KWA3ScalarHolderAssembly.compact_hessian_holder d beta hb hI hSch K hK ho
  have hΩ := heightWindow_height K eta heta1
  refine ⟨eta,heta,heta1,weightedHolder_pi hΩ _ (fun axis=>weightedHolder_pi hΩ _ (fun i=>?_))⟩
  have hrow := weightedHolder_linear (ContinuousLinearMap.proj i.castSucc) hh
  have ht : WeightedHolderOn (heightWindow K eta) (beta-2) (1/3)
      (fun p=>timeSpatial (hessianError d p i.castSucc) axis) := by
    fin_cases axis
    · simpa only [timeSpatial] using weightedHolder_zero (heightWindow K eta) (beta-2) (1/3) (E:=ℝ)
    · exact weightedHolder_linear (ContinuousLinearMap.proj 0) hrow
    · exact weightedHolder_linear (ContinuousLinearMap.proj 1) hrow
    · exact weightedHolder_linear (ContinuousLinearMap.proj 2) hrow
  have hr := weightedHolder_lower_weight hΩ (show beta-2≤0 by linarith)
    (by norm_num : (0:ℝ)<1/3) (by norm_num : (1:ℝ)/3≤1)
    (reference_jet_holder d K hK ho eta heta1 i axis)
  apply weightedHolder_congr _ (weightedHolder_add ht hr)
  intro p hp
  exact (tangent_gradient_derivative d hI.base.smooth p hp.2.1 (ho hp.1) i axis).symm

end KWA3ActualSourceHolderScalarJets

