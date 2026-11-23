import Input2OrdinaryPhaseRegularity142
import Input2OrdinaryPhaseAlgebra139
import ActionDecomposition336
set_option autoImplicit false
open KWSzaHtail258
open scoped BigOperators
namespace Input2OrdinaryActionConjugation143

open Input2OrdinaryPhaseAlgebra139

theorem Rc_add (a b : ℝ) (z w : CValue) : Rc a b (z + w) = Rc a b z + Rc a b w := by
  refine cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_) <;>
    simp only [Rc_0, Rc_1, Rc_2, PiLp.add_apply] <;> ring

theorem Rc_smul (a b t : ℝ) (z : CValue) : Rc a b (t • z) = t • Rc a b z := by
  refine cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_) <;>
    simp only [Rc_0, Rc_1, Rc_2, PiLp.smul_apply, Complex.real_smul] <;> ring

/-- `Rc a b` as a real continuous linear map on the finite-dimensional fibre. -/
noncomputable def RcL (a b : ℝ) : CValue →L[ℝ] CValue :=
  LinearMap.toContinuousLinearMap
    { toFun := Rc a b
      map_add' := Rc_add a b
      map_smul' := fun t z => Rc_smul a b t z }

theorem RcL_apply (a b : ℝ) (z : CValue) : RcL a b z = Rc a b z := rfl

/-- `Rc` is affine in its two real parameters. -/
theorem Rc_affine (a b : ℝ) (z : CValue) :
    Rc a b z = Rc 0 0 z + a • (Rc 1 0 z - Rc 0 0 z) + b • (Rc 0 1 z - Rc 0 0 z) := by
  refine cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_) <;>
    simp only [Rc_0, Rc_1, Rc_2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Complex.real_smul] <;> push_cast <;> ring

/-- Product rule for the variable colour phase applied to a variable field. -/
theorem Rc_field_fderiv {c s : (Fin 3 → ℝ) → ℝ} {u : (Fin 3 → ℝ) → CValue} {x : Fin 3 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hs : DifferentiableAt ℝ s x)
    (hu : DifferentiableAt ℝ u x) (e : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun p => Rc (c p) (s p) (u p)) x ∧
    fderiv ℝ (fun p => Rc (c p) (s p) (u p)) x e =
      Rc (c x) (s x) (fderiv ℝ u x e) + fderiv ℝ c x e • (Rc 1 0 (u x) - Rc 0 0 (u x)) +
        fderiv ℝ s x e • (Rc 0 1 (u x) - Rc 0 0 (u x)) := by
  have h0 := (RcL 0 0).hasFDerivAt.comp x hu.hasFDerivAt
  have h1 := (RcL 1 0 - RcL 0 0).hasFDerivAt.comp x hu.hasFDerivAt
  have h2 := (RcL 0 1 - RcL 0 0).hasFDerivAt.comp x hu.hasFDerivAt
  have H := (h0.add (hc.hasFDerivAt.smul h1)).add (hs.hasFDerivAt.smul h2)
  have hfun : (fun p => Rc (c p) (s p) (u p)) =
      fun p => ((RcL 0 0 ∘ u) p + c p • ((RcL 1 0 - RcL 0 0) ∘ u) p) +
        s p • ((RcL 0 1 - RcL 0 0) ∘ u) p := by
    funext p
    simp only [Function.comp, ContinuousLinearMap.sub_apply, RcL_apply]
    rw [Rc_affine (c p) (s p) (u p), add_assoc]
  rw [hfun]
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.sub_apply, Function.comp, RcL_apply, smul_sub]
  rw [Rc_affine (c x) (s x) (fderiv ℝ u x e)]
  simp only [smul_sub]
  abel

/-- At a differentiable field the literal coordinate-derivative array is the
Fréchet derivative along the coordinate vector. -/
theorem delta_eq_fderiv (j : Fin 3) (v : (Fin 3 → ℝ) → CValue) (x : Fin 3 → ℝ)
    (hv : DifferentiableAt ℝ v x) :
    KWPair336.delta j v x = fderiv ℝ v x (Pi.single j 1) := by
  have hv' : HasFDerivAt v (fderiv ℝ v x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hv.hasFDerivAt
  have hline := hv'.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))
  apply PiLp.ext
  rintro ⟨r, k⟩
  let P : CValue →L[ℝ] ℂ :=
    (EuclideanSpace.proj (r, k) : CValue →L[ℂ] ℂ).restrictScalars ℝ
  have hre := (Complex.reCLM.comp P).hasFDerivAt.comp_hasDerivAt (x j) hline
  have him := (Complex.imCLM.comp P).hasFDerivAt.comp_hasDerivAt (x j) hline
  simp only [KWPair336.delta, KWPairPrincipal314.complexify,
    KWA3StaticSlices.spatialCoordDeriv]
  rw [show (fun s => (v (Function.update x j s) (r, k)).re) =
      (Complex.reCLM.comp P) ∘ (v ∘ Function.update x j) from rfl, hre.deriv,
    show (fun s => (v (Function.update x j s) (r, k)).im) =
      (Complex.imCLM.comp P) ∘ (v ∘ Function.update x j) from rfl, him.deriv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm]
  exact Complex.re_add_im _

theorem Rc_zero (a b : ℝ) : Rc a b 0 = 0 := by
  refine cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_) <;>
    simp only [Rc_0, Rc_1, Rc_2, PiLp.zero_apply, mul_zero, sub_zero, add_zero]

/-- Additivity of the literal principal maps, through the accepted real symbol. -/
theorem principal_add (j : Fin 3) (z w : CValue) :
    KWPairPrincipal314.principal j (z + w) =
      KWPairPrincipal314.principal j z + KWPairPrincipal314.principal j w := by
  have hre : KWPairPrincipal314.reSlots (z + w) =
      KWPairPrincipal314.reSlots z + KWPairPrincipal314.reSlots w := by
    funext r k
    simp only [KWPairPrincipal314.reSlots, PiLp.add_apply, Complex.add_re, Pi.add_apply]
  have him : KWPairPrincipal314.imSlots (z + w) =
      KWPairPrincipal314.imSlots z + KWPairPrincipal314.imSlots w := by
    funext r k
    simp only [KWPairPrincipal314.imSlots, PiLp.add_apply, Complex.add_im, Pi.add_apply]
  have hm : ∀ (Mx : KWA3TransverseSymmetry.CoefficientMatrix) (a b : Fin 8 → KWStaticKWAlgebra.Vec),
      KWA3TransverseSymmetry.matrixAction Mx (a + b) =
        KWA3TransverseSymmetry.matrixAction Mx a + KWA3TransverseSymmetry.matrixAction Mx b := by
    intro Mx a b
    funext r k
    simp only [KWA3TransverseSymmetry.matrixAction, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [KWPairPrincipal314.principal_real_symbol, KWPairPrincipal314.principal_real_symbol,
    KWPairPrincipal314.principal_real_symbol, hre, him, hm, hm, KWPair336.complexify_add]

theorem ordinary_action_conjugation (d : KWTargetApproximation.Data) :
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let R : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let Ri : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let X : (Fin 3 → ℝ) → Fin 3 → CValue → CValue := fun x j z =>
    Ri x (fderiv ℝ (fun p : Fin 3 → ℝ => R p z) x (Pi.single j 1))
  let WN : (Fin 3 → ℝ) → CValue → CValue := fun x z =>
    (∑ j : Fin 3, G j (X x j z)) +
      Ri x (KWPairConsumer330.potential d x (R x z)) -
      (x 2)⁻¹ • M z
  ∀ x : Fin 3 → ℝ, 0 < B x → 0 < x 2 →
    ∀ u : (Fin 3 → ℝ) → CValue, DifferentiableAt ℝ u x →
      Ri x (KWHx608.action603 d (fun p => R p (u p)) x) =
        (∑ j : Fin 3, G j (fderiv ℝ u x (Pi.single j 1))) +
          (x 2)⁻¹ • M (u x) + WN x (u x) := by
  intro B c s R Ri G M X WN x hB _hy u hu
  have hreg := (Input2OrdinaryPhaseRegularity142.ordinary_phase_regularity d).1 x hB
  have hc : DifferentiableAt ℝ c x := hreg.1.differentiableAt (by norm_num)
  have hs : DifferentiableAt ℝ s x := hreg.2.1.differentiableAt (by norm_num)
  have hcs : c x ^ 2 + s x ^ 2 = 1 := hreg.2.2.1
  have hv : DifferentiableAt ℝ (fun p => Rc (c p) (s p) (u p)) x :=
    (Rc_field_fderiv hc hs hu 0).1
  have hconst : ∀ (z : CValue) (e : Fin 3 → ℝ), fderiv ℝ (fun p => Rc (c p) (s p) z) x e =
      fderiv ℝ c x e • (Rc 1 0 z - Rc 0 0 z) + fderiv ℝ s x e • (Rc 0 1 z - Rc 0 0 z) := by
    intro z e
    have h := (Rc_field_fderiv (u := fun _ => z) hc hs (differentiableAt_const z) e).2
    simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, Rc_zero,
      zero_add] at h
    exact h
  have hdelta : ∀ j : Fin 3, KWPair336.delta j (fun p => Rc (c p) (s p) (u p)) x =
      fderiv ℝ (fun p => Rc (c p) (s p) (u x)) x (Pi.single j 1) +
        Rc (c x) (s x) (fderiv ℝ u x (Pi.single j 1)) := by
    intro j
    rw [delta_eq_fderiv j _ x hv, (Rc_field_fderiv hc hs hu _).2, hconst]
    abel
  have hinv : ∀ z, Rc (c x) (-(s x)) (Rc (c x) (s x) z) = z := R_inv_left (c x) (s x) hcs
  show Rc (c x) (-(s x)) (KWHx608.action603 d (fun p => Rc (c p) (s p) (u p)) x) =
    (∑ j : Fin 3, KWPairPrincipal314.principal j (fderiv ℝ u x (Pi.single j 1))) +
      (x 2)⁻¹ • M (u x) +
      ((∑ j : Fin 3, KWPairPrincipal314.principal j
          (Rc (c x) (-(s x)) (fderiv ℝ (fun p => Rc (c p) (s p) (u x)) x (Pi.single j 1)))) +
        Rc (c x) (-(s x)) (KWPairConsumer330.potential d x (Rc (c x) (s x) (u x))) -
        (x 2)⁻¹ • M (u x))
  rw [KWPair336.action_decomposition]
  simp only [hdelta, Fin.sum_univ_three, Rc_add, principal_add, ← principal_R, hinv]
  abel

end Input2OrdinaryActionConjugation143

set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.Rc_add
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.Rc_smul
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.RcL
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.RcL_apply
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.Rc_affine
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.Rc_field_fderiv
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.delta_eq_fderiv
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.Rc_zero
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.principal_add
set_option pp.fullNames true in
#print Input2OrdinaryActionConjugation143.ordinary_action_conjugation
#print axioms Input2OrdinaryActionConjugation143.ordinary_action_conjugation
