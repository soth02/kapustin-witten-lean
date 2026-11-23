import A1IntegralWeight
import FrameFieldJets

/-! Actual first jets of a one-form pullback. The derivative of the inverse
Jacobian is retained; all coefficients below are derivatives of the map. -/
noncomputable section
namespace KWA1PullbackJets
open KWTargetPerturbation KWStaticKWAlgebra KWAlignedAugmentedSource
open KWStaticKWReconstruction (derivatives)
open scoped ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

def jacobianJet (H:Point→Point) (p:Point) (axis:Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fderiv ℝ (jacobian H) p (coordinateVector axis)

def valuePull (K:Matrix (Fin 4) (Fin 4) ℝ) (a:Fields) : Fields :=
  fun i k=>∑j:Fin 4,K j i*a j k

def jetPull (K:Matrix (Fin 4) (Fin 4) ℝ)
    (dK:Fin 4→Matrix (Fin 4) (Fin 4) ℝ) (a:Fields) (da:Jets) : Jets :=
  fun axis i k=>∑j:Fin 4,
    (dK axis j i*a j k+K j i*(∑mu:Fin 4,K mu axis*da mu j k))

theorem jacobian_smooth (H:Point→Point) (hH:ContDiff ℝ (∞:WithTop ℕ∞) H) :
    ContDiff ℝ (∞:WithTop ℕ∞) (jacobian H) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ ℝ j).comp
    ((hH.fderiv_right (by simp)).clm_apply contDiff_const)

theorem fderiv_coordinate (A:Field) (p:Point) (hA:DifferentiableAt ℝ A p)
    (axis:Fin 4) :
    fderiv ℝ A p (coordinateVector axis)=derivatives A p axis := by
  have hp : HasDerivAt (fun t:ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
    simpa [coordinateVector] using hasDerivAt_update p axis (p axis)
  have hA' : HasFDerivAt A (fderiv ℝ A p) (Function.update p axis (p axis)) := by simpa using hA.hasFDerivAt
  have hh:=hA'.comp_hasDerivAt (p axis) hp
  ext i k
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hh i) k).deriv).symm

theorem fderiv_expansion (A:Field) (p v:Point) (hA:DifferentiableAt ℝ A p) :
    fderiv ℝ A p v=∑mu:Fin 4,v mu • derivatives A p mu := by
  have hv:v=∑mu:Fin 4,v mu • coordinateVector mu := by
    ext i
    simp [coordinateVector,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  conv_lhs=>rw [hv]
  simp only [map_sum,map_smul,fderiv_coordinate A p hA]

theorem pullback_value (H:Point→Point) (A:Field) (p:Point) :
    oneFormPullback H A p=valuePull (jacobian H p) (A (H p)) := rfl

/-- This is the product and chain rule for the actual pullback, not supplied
jets. In particular the second term contains two inverse-Jacobian factors
when H is an inverse coordinate map. -/
theorem pullback_jets (H:Point→Point) (hH:ContDiff ℝ (∞:WithTop ℕ∞) H)
    (A:Field) (p:Point) (hA:DifferentiableAt ℝ A (H p)) :
    derivatives (oneFormPullback H A) p=
      jetPull (jacobian H p) (jacobianJet H p) (A (H p)) (derivatives A (H p)) := by
  let Q:KWFrameFieldJets.FrameMap:=fun x i j=>jacobian H x j i
  have hJ: DifferentiableAt ℝ (jacobian H) p:=
    (jacobian_smooth H hH).differentiable (by simp) p
  have hQ: DifferentiableAt ℝ Q p:=by
    apply differentiableAt_pi.mpr; intro i
    apply differentiableAt_pi.mpr; intro j
    exact differentiableAt_pi.mp (differentiableAt_pi.mp hJ j) i
  have hH':DifferentiableAt ℝ H p:=hH.differentiable (by simp) p
  have hAH:DifferentiableAt ℝ (A∘H) p:=hA.comp p hH'
  have he:oneFormPullback H A=KWFrameFieldJets.rotatedField Q (A∘H) := rfl
  have hP:DifferentiableAt ℝ (oneFormPullback H A) p:=by
    rw [he]; exact KWFrameFieldJets.rotated_differentiable Q (A∘H) p hQ hAH
  funext axis
  rw [←fderiv_coordinate _ _ hP,he,
    KWFrameFieldJets.rotated_fderiv Q (A∘H) p _ hQ hAH]
  unfold KWFrameFieldJets.productJet
  rw [fderiv_comp p hA hH',ContinuousLinearMap.comp_apply,
    fderiv_expansion A (H p) _ hA]
  have hq (i j:Fin 4):
      (fderiv ℝ Q p (coordinateVector axis)) i j=jacobianJet H p axis j i := by
    have h:=hQ.hasFDerivAt
    have h':=hJ.hasFDerivAt
    exact congrArg (fun L:Point→L[ℝ]ℝ=>L (coordinateVector axis))
      ((hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp h i) j).unique
        (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp h' j) i))
  simp_rw [hq]
  ext i k
  simp only [KWFrameFieldJets.productJet,jetPull,Finset.sum_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Q,Function.comp_apply,jacobian]

end KWA1PullbackJets
