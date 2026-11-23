import Pairing354
open KWTargetApproximation KWMinimumTarget KWHx644 KWHx612 KWHx608
open KWSzaHtail258 KWSeamm280 MeasureTheory
open scoped ComplexConjugate InnerProductSpace ContDiff
set_option autoImplicit false
noncomputable section
namespace Input2ActualDomain

def conjugateFibre : CValue →L[ℝ] CValue :=
  LinearMap.toContinuousLinearMap (⟨⟨fun u j => conj (u j), fun u v => by
    apply PiLp.ext;intro i;exact map_add _ _ _⟩,fun c u => by
    apply PiLp.ext;intro i;change conj ((c:ℂ)*u i)=(c:ℂ)*conj (u i);simp⟩ : CValue →ₗ[ℝ] CValue)

theorem fibre_coord (u : CValue) (j : Fin 8 × Fin 3) : conjugateFibre u j=conj (u j) := rfl

theorem fibre_twice (u : CValue) : conjugateFibre (conjugateFibre u)=u := by
  apply PiLp.ext;intro i;simp only [fibre_coord,map_star,starRingEnd_apply,star_star]

theorem fibre_inner (u v : CValue) : ⟪conjugateFibre u,conjugateFibre v⟫_ℂ=conj ⟪u,v⟫_ℂ := by
  simp only [PiLp.inner_apply,fibre_coord,RCLike.inner_apply,map_sum,map_mul,map_star,starRingEnd_apply,star_star]

def conjugateL2 := conjugateFibre.compLpL 2 muX
theorem conjugate_rep (v : Carrier muX) : (conjugateL2 v : X3→CValue)=ᵐ[muX] fun x => conjugateFibre (v x) :=
  conjugateFibre.coeFn_compLp v

theorem conjugate_twice (v : Carrier muX) : conjugateL2 (conjugateL2 v)=v := by
  apply Lp.ext
  filter_upwards [conjugate_rep v,conjugate_rep (conjugateL2 v)] with x h h'
  rw [h',h,fibre_twice]

theorem conjugate_smul (a : ℂ) (v : Carrier muX) :
    conjugateL2 (a • v)=conj a • conjugateL2 v := by
  apply Lp.ext
  filter_upwards [conjugate_rep (a • v),conjugate_rep v,Lp.coeFn_smul a v,
    Lp.coeFn_smul (conj a) (conjugateL2 v)] with x hl hv hsm hsm'
  rw [hl,hsm,hsm',Pi.smul_apply,Pi.smul_apply,hv]
  apply PiLp.ext;intro j;change conj (a*v x j)=conj a*conj (v x j);exact map_mul _ _ _

theorem conjugate_inner (u v : Carrier muX) : ⟪conjugateL2 u,conjugateL2 v⟫_ℂ=conj ⟪u,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards [conjugate_rep u,conjugate_rep v] with x hu hv
  rw [hu,hv,fibre_inner]

def conjugateTest (v : testSpace) : testSpace := by
  let w := conjugateFibre ∘ v.1
  have s : tsupport w=tsupport v.1 := by
    apply congrArg closure
    ext x
    change conjugateFibre (v.1 x)≠0 ↔ v.1 x≠0
    constructor
    · intro h e;exact h (e ▸ conjugateFibre.map_zero)
    · intro h e;apply h
      rw [←fibre_twice (v.1 x),e,map_zero]
  refine ⟨w,conjugateFibre.contDiff.comp v.2.1,?_,s.symm ▸ v.2.2.2⟩
  change IsCompact (tsupport w)
  rw [s];exact v.2.2.1

theorem action_conjugate (d : Data) (v : testSpace) (x : X3) :
    action603 d (conjugateTest v) x=conjugateFibre (action603 d v x) := by
  have realEq : liftReal603 (conjugateTest v)=liftReal603 v := by
    apply Prod.ext <;> funext p i k <;> exact Complex.conj_re _
  have imagEq : liftImag603 (conjugateTest v)=(-1:ℝ) • liftImag603 v := by
    apply Prod.ext <;> funext p i k <;> change (conj (_:ℂ)).im=(-1:ℝ)*_ <;> rw [Complex.conj_im,neg_one_mul] <;> rfl
  apply PiLp.ext;intro j
  simp only [fibre_coord,action603,realEq,imagEq,KWHx637.transverse_smul,Pi.smul_apply,smul_eq_mul,
    neg_one_mul,Complex.ofReal_neg,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem core_conjugate (d : Data) (h : ScalarSmooth d) (v : testSpace) :
    (testEquiv (conjugateTest v) : Carrier muX)=conjugateL2 (testEquiv v) ∧
      T_d d h (testEquiv (conjugateTest v))=conjugateL2 (T_d d h (testEquiv v)) := by
  constructor
  · apply Lp.ext
    filter_upwards [q_rep _ (conjugateTest v).2,q_rep _ v.2,conjugate_rep (testEquiv v)] with x ha hb hc
    change q _ (conjugateTest v).2 x=_
    rw [ha,hc]
    change conjugateFibre (v.1 x)=conjugateFibre (q v.1 v.2 x)
    rw [hb]
  · apply Lp.ext
    filter_upwards [T_d_rep d h (conjugateTest v),T_d_rep d h v,conjugate_rep (T_d d h (testEquiv v))] with x ha hb hc
    rw [ha,hc,hb,action_conjugate]

end Input2ActualDomain
