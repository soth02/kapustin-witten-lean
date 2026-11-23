import LeibAction364
import CommRep360
import Density644R277

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace
namespace KWCommIntegral368
open MeasureTheory KWSeamm280 KWSzaHtail258 KWHx608 KWHx612 KWPairPrincipal314

theorem real_slide (r : ℝ) (z t : CValue) :
    ⟪(r : ℂ) • z, t⟫_ℂ = ⟪z, (r : ℂ) • t⟫_ℂ := by
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem correction_transfer (r : Fin 3 → ℝ) (z t : CValue) :
    ⟪∑ j : Fin 3, (r j : ℂ) • principal j z, t⟫_ℂ =
      -⟪z, ∑ j : Fin 3, (r j : ℂ) • principal j t⟫_ℂ := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, principal_skew, mul_neg, Finset.sum_neg_distrib]

theorem comm_integral (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (χ : X3 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (v : testSpace)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain) :
    (∫ x, ⟪action603 d v.val x, ((χ x : ℝ) : ℂ) •
      ((u : Carrier muX) : X3 → CValue) x⟫_ℂ ∂muX) =
    ∫ x, ⟪v.val x, ((χ x : ℝ) : ℂ) •
      ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue) x +
      ∑ j : Fin 3, ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ) •
        principal j (((u : Carrier muX) : X3 → CValue) x)⟫_ℂ ∂muX := by
  classical
  let w : testSpace := ⟨fun x => (χ x : ℂ) • v.val x,
    KWLeibSmul359.test_smul_real χ hχ v⟩
  let a : Carrier muX := u
  let b : Carrier muX := LinearPMap.adjoint (KWHx644.T_d d hs) u
  let cv : X3 → CValue := fun x => (χ x : ℂ) • action603 d v.val x
  let bv : X3 → CValue := fun x =>
    ∑ j : Fin 3, (fderiv ℝ χ x (Pi.single j 1) : ℂ) • principal j (v.val x)
  let bu : X3 → CValue := fun x =>
    ∑ j : Fin 3, (fderiv ℝ χ x (Pi.single j 1) : ℂ) •
      principal j ((a : X3 → CValue) x)
  have hw (x : X3) : action603 d w.val x = cv x + bv x :=
    KWLeibAction364.action_smul_real d χ hχ v x
  have hbfield : bv = fun x => action603 d w.val x - cv x := by
    funext x
    rw [hw]
    abel
  have hcveq : cv = fun x => χ x • action603 d v.val x := by
    funext x
    exact KWLeibSmul359.cast_smul (χ x) (action603 d v.val x)
  have hcv : Continuous cv := by
    rw [hcveq]
    exact hχ.continuous.smul (KWHx637.actionContinuous d hs v.val v.property)
  have hcvcompact : HasCompactSupport cv :=
    HasCompactSupport.smul_left (f := fun x => (χ x : ℂ))
      (action_compact d v.val v.property.2.1)
  have hbcont : Continuous bv := by
    rw [hbfield]
    exact (KWHx637.actionContinuous d hs w.val w.property).sub hcv
  have hbcompact : HasCompactSupport bv := by
    apply v.property.2.1.mono'
    intro x hx
    by_contra hn
    have hvzero : v.val x = 0 := by
      by_contra hnonzero
      exact hn (subset_closure hnonzero)
    apply hx
    simp only [bv, hvzero, KWPrincipalIBP345.principal_zero, smul_zero, Finset.sum_const_zero]
  have hiw := (KWCommRep360.compact_pair_integrable (action603 d w.val)
    (KWHx637.actionContinuous d hs w.val w.property)
    (action_compact d w.val w.property.2.1) a).1
  have hibv := (KWCommRep360.compact_pair_integrable bv hbcont hbcompact a).1
  have hicvb := (KWCommRep360.compact_pair_integrable w.val
    w.property.1.continuous w.property.2.1 b).1
  have htransfer (x : X3) : ⟪bv x, (a : X3 → CValue) x⟫_ℂ =
      -⟪v.val x, bu x⟫_ℂ :=
    correction_transfer (fun j => fderiv ℝ χ x (Pi.single j 1)) _ _
  have hicorr : Integrable (fun x => ⟪v.val x, bu x⟫_ℂ) muX := by
    apply hibv.neg.congr
    exact Filter.Eventually.of_forall (fun x => by
      simp only [Pi.neg_apply, htransfer, neg_neg])
  have hadj : (∫ x, ⟪action603 d w.val x, (a : X3 → CValue) x⟫_ℂ ∂muX) =
      ∫ x, ⟪w.val x, (b : X3 → CValue) x⟫_ℂ ∂muX := by
    rw [← KWCommRep360.action_inner_rep d hs w a,
      ← KWCommRep360.test_inner_rep w b]
    exact (LinearPMap.adjoint_isFormalAdjoint (KWHx644.T_d_dense d hs)).symm
      (KWHx644.testEquiv w) u
  have hl (x : X3) : ⟪action603 d v.val x, (χ x : ℂ) • (a : X3 → CValue) x⟫_ℂ =
      ⟪action603 d w.val x, (a : X3 → CValue) x⟫_ℂ + ⟪v.val x, bu x⟫_ℂ := by
    rw [← real_slide, hw, inner_add_left, htransfer]
    change ⟪cv x, (a : X3 → CValue) x⟫_ℂ = _
    abel
  have hr (x : X3) : ⟪v.val x, (χ x : ℂ) • (b : X3 → CValue) x + bu x⟫_ℂ =
      ⟪w.val x, (b : X3 → CValue) x⟫_ℂ + ⟪v.val x, bu x⟫_ℂ := by
    rw [inner_add_right, ← real_slide]
  change (∫ x, ⟪action603 d v.val x, (χ x : ℂ) • (a : X3 → CValue) x⟫_ℂ ∂muX) =
    ∫ x, ⟪v.val x, (χ x : ℂ) • (b : X3 → CValue) x + bu x⟫_ℂ ∂muX
  calc
    _ = ∫ x, ⟪action603 d w.val x, (a : X3 → CValue) x⟫_ℂ +
        ⟪v.val x, bu x⟫_ℂ ∂muX := integral_congr_ae (Filter.Eventually.of_forall hl)
    _ = (∫ x, ⟪action603 d w.val x, (a : X3 → CValue) x⟫_ℂ ∂muX) +
        ∫ x, ⟪v.val x, bu x⟫_ℂ ∂muX := integral_add hiw hicorr
    _ = (∫ x, ⟪w.val x, (b : X3 → CValue) x⟫_ℂ ∂muX) +
        ∫ x, ⟪v.val x, bu x⟫_ℂ ∂muX := congrArg (fun z : ℂ => z + _) hadj
    _ = ∫ x, ⟪w.val x, (b : X3 → CValue) x⟫_ℂ +
        ⟪v.val x, bu x⟫_ℂ ∂muX := (integral_add hicvb hicorr).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun x => (hr x).symm))

end KWCommIntegral368
