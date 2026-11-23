import Domain612R277
import Input2OrdinaryActionConjugation143
set_option autoImplicit false
open Set KWSeamm280 KWSzaHtail258
open scoped BigOperators ContDiff
namespace Input2OrdinaryInverseGaugeTest155

/-- The literal action at `x` depends only on the germ of the field at `x`
(accepted336 decomposition plus accepted777 `delta_eq_fderiv`): local equality of
fields, not pointwise equality of values, is what transports the action. -/
theorem action_congr (d : KWTargetApproximation.Data) {f g : X3 → CValue} {x : X3}
    (hfg : f =ᶠ[nhds x] g) (hg : DifferentiableAt ℝ g x) :
    KWHx608.action603 d f x = KWHx608.action603 d g x := by
  have hf : DifferentiableAt ℝ f x := hg.congr_of_eventuallyEq hfg
  have h1 : ∀ j : Fin 3, KWPair336.delta j f x = fderiv ℝ f x (Pi.single j 1) :=
    fun j => Input2OrdinaryActionConjugation143.delta_eq_fderiv j f x hf
  have h2 : ∀ j : Fin 3, KWPair336.delta j g x = fderiv ℝ g x (Pi.single j 1) :=
    fun j => Input2OrdinaryActionConjugation143.delta_eq_fderiv j g x hg
  rw [KWPair336.action_decomposition, KWPair336.action_decomposition]
  simp only [h1, h2, hfg.fderiv_eq, hfg.eq_of_nhds]

/-- The spatial boundary modulus is continuous (accepted772 `B_spatial`). -/
theorem B_continuous (d : KWTargetApproximation.Data) :
    Continuous (fun x : X3 => KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) := by
  have hB : (fun x : X3 => KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) =
      fun x : X3 => Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) :=
    funext fun x => Input2OrdinaryPhaseRegularity142.B_spatial d x
  rw [hB]
  exact (by fun_prop :
    Continuous fun x : X3 => (x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2).sqrt

theorem inverse_gauge_test
  (d : KWTargetApproximation.Data) (v : KWHx612.testSpace) :
  let B : X3 → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : X3 → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : X3 → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let R : X3 → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let Ri : X3 → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let X : X3 → Fin 3 → CValue → CValue := fun x j z =>
    Ri x (fderiv ℝ (fun p : X3 => R p z) x (Pi.single j 1))
  let WN : X3 → CValue → CValue := fun x z =>
    (∑ j : Fin 3, G j (X x j z)) +
      Ri x (KWPairConsumer330.potential d x (R x z)) -
      (x 2)⁻¹ • M z
  let HN : (X3 → CValue) → X3 → CValue := fun w x =>
    (∑ j : Fin 3, G j (fderiv ℝ w x (Pi.single j 1))) +
      (x 2)⁻¹ • M (w x)
  let w : X3 → CValue := fun x => Ri x (v.val x)
  (tsupport v.val ⊆ {x : X3 | 0 < B x}) →
    ContDiff ℝ 1 w ∧
      tsupport w ⊆ tsupport v.val ∧
      (∀ x : X3, 0 < B x → 0 < x 2 →
        HN w x = Ri x (KWHx608.action603 d v.val x) - WN x (w x)) := by
  intro B c s R Ri G M X WN HN w hsupp
  have hreg := (Input2OrdinaryPhaseRegularity142.ordinary_phase_regularity d).1
  have hT : KWHx608.Test603 v.val := v.2
  have hv1 : ContDiff ℝ 1 v.val := hT.1.of_le (by exact_mod_cast le_top)
  -- Global C1: phase regularity on `{B>0}`, an actual zero neighbourhood elsewhere.
  have hw : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport v.val
    · have hB : 0 < B x := hsupp hx
      have hc1 : ContDiffAt ℝ 1 c x := (hreg x hB).1.of_le (by norm_num)
      have hs1 : ContDiffAt ℝ 1 s x := (hreg x hB).2.1.of_le (by norm_num)
      have hva : ContDiffAt ℝ 1 v.val x := hv1.contDiffAt
      have hfun : w = fun p =>
          (Input2OrdinaryActionConjugation143.RcL 0 0 (v.val p) +
            c p • (Input2OrdinaryActionConjugation143.RcL 1 0 -
              Input2OrdinaryActionConjugation143.RcL 0 0) (v.val p)) +
          (-(s p)) • (Input2OrdinaryActionConjugation143.RcL 0 1 -
              Input2OrdinaryActionConjugation143.RcL 0 0) (v.val p) := by
        funext p
        show Input2OrdinaryPhaseAlgebra139.Rc (c p) (-(s p)) (v.val p) = _
        simp only [ContinuousLinearMap.sub_apply, Input2OrdinaryActionConjugation143.RcL_apply]
        exact Input2OrdinaryActionConjugation143.Rc_affine (c p) (-(s p)) (v.val p)
      rw [hfun]
      exact (((Input2OrdinaryActionConjugation143.RcL 0 0).contDiff.contDiffAt.comp x hva).add
        (hc1.smul ((Input2OrdinaryActionConjugation143.RcL 1 0 -
          Input2OrdinaryActionConjugation143.RcL 0 0).contDiff.contDiffAt.comp x hva))).add
        (hs1.neg.smul ((Input2OrdinaryActionConjugation143.RcL 0 1 -
          Input2OrdinaryActionConjugation143.RcL 0 0).contDiff.contDiffAt.comp x hva))
    · have hz : v.val =ᶠ[nhds x] 0 := not_mem_tsupport_iff_eventuallyEq.1 hx
      have hw0 : w =ᶠ[nhds x] fun _ => 0 := hz.mono fun p hp => by
        show Input2OrdinaryPhaseAlgebra139.Rc (c p) (-(s p)) (v.val p) = 0
        rw [hp]
        exact Input2OrdinaryActionConjugation143.Rc_zero _ _
      exact contDiffAt_const.congr_of_eventuallyEq hw0
  refine ⟨hw, ?_, ?_⟩
  · -- `Rc_zero` gives `support w ⊆ support v`; take closures.
    apply closure_mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    show Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x)) (v.val x) = 0
    rw [h0]
    exact Input2OrdinaryActionConjugation143.Rc_zero _ _
  · intro x hB hy
    have hwx : DifferentiableAt ℝ w x := hw.differentiable le_rfl x
    have hvx : DifferentiableAt ℝ v.val x := hv1.differentiable le_rfl x
    -- `R * w = v` on an actual neighbourhood of `x` (circle law on the open set `{B>0}`).
    have hnear : ∀ᶠ p in nhds x, 0 < B p :=
      continuousAt_const.eventually_lt (B_continuous d).continuousAt hB
    have hloc : (fun p => R p (w p)) =ᶠ[nhds x] v.val := hnear.mono fun p hp =>
      Input2OrdinaryPhaseAlgebra139.R_inv_right (c p) (s p) (hreg p hp).2.2.1 (v.val p)
    have haction : KWHx608.action603 d (fun p => R p (w p)) x =
        KWHx608.action603 d v.val x := action_congr d hloc hvx
    have H : Ri x (KWHx608.action603 d (fun p => R p (w p)) x) = HN w x + WN x (w x) :=
      Input2OrdinaryActionConjugation143.ordinary_action_conjugation d x hB hy w hwx
    rw [haction] at H
    exact eq_sub_of_add_eq H.symm

end Input2OrdinaryInverseGaugeTest155
