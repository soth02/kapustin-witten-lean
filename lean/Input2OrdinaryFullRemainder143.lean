import Input2OrdinaryPhaseDifferential142
import Input2OrdinaryGaugedPotentialLimit139
import Input2OrdinaryModelPolynomial141
import Input2PotentialJointContinuity070
import Input2PotentialFiniteApplication449
set_option autoImplicit false
open Set KWSzaHtail258
open scoped BigOperators InnerProductSpace
namespace Input2OrdinaryFullRemainder143

/-! Helper lemmas. Spatial/time identities of the literal polynomial (as in accepted 772),
fibre algebra of `Rc` (accepted 761), principal maps (accepted 328/765) and continuity. -/

theorem Pr_pt (d : KWTargetApproximation.Data) (p : Fin 4 → ℝ) :
    KWTargetApproximation.Pr d p = p 1 ^ 2 - p 2 ^ 2 - d.a ^ 2 := by
  simp [KWTargetApproximation.Pr, KWTargetApproximation.roots,
    KWScalarCoordinateBridge.polyRe, KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor]
  ring

theorem Pi_pt (d : KWTargetApproximation.Data) (p : Fin 4 → ℝ) :
    KWTargetApproximation.Pi d p = 2 * p 1 * p 2 := by
  simp [KWTargetApproximation.Pi, KWTargetApproximation.roots,
    KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor]
  ring

/-- The boundary modulus ignores the time coordinate. -/
theorem modulus_time (d : KWTargetApproximation.Data) (q : Fin 3 → ℝ) :
    KWTargetApproximation.boundaryModulus d q =
      KWTargetApproximation.boundaryModulus d ![0, q 1, q 2] := by
  rw [KWTargetApproximation.boundaryModulus, KWTargetApproximation.boundaryModulus,
    Pr_pt, Pi_pt, Pr_pt, Pi_pt]
  all_goals rfl

theorem c_time (d : KWTargetApproximation.Data) (q : Fin 3 → ℝ) :
    KWTargetApproximation.Pr d (KWTargetApproximation.extendPoint q 0) /
        KWTargetApproximation.boundaryModulus d q =
      KWTargetApproximation.Pr d ![0, q 1, q 2, 0] /
        KWTargetApproximation.boundaryModulus d ![0, q 1, q 2] := by
  rw [modulus_time d q, Pr_pt, Pr_pt]
  all_goals rfl

theorem s_time (d : KWTargetApproximation.Data) (q : Fin 3 → ℝ) :
    KWTargetApproximation.Pi d (KWTargetApproximation.extendPoint q 0) /
        KWTargetApproximation.boundaryModulus d q =
      KWTargetApproximation.Pi d ![0, q 1, q 2, 0] /
        KWTargetApproximation.boundaryModulus d ![0, q 1, q 2] := by
  rw [modulus_time d q, Pi_pt, Pi_pt]
  all_goals rfl

/-- Accepted 768 at the spatial phase values. -/
theorem pot768 (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set KWTargetApproximation.BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ KWTargetBoundary.ordinaryBoundary d) (eps : ℝ) (heps : 0 < eps) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ q : KWTargetApproximation.BoundaryPoint, q ∈ K →
      ∀ y : ℝ, 0 < y → y < eta → ∀ z : CValue,
        ‖y • KWPairConsumer330.potential d ![q 1, q 2, y]
            (Input2OrdinaryPhaseAlgebra139.Rc
              (KWTargetApproximation.Pr d ![0, q 1, q 2, 0] /
                KWTargetApproximation.boundaryModulus d ![0, q 1, q 2])
              (KWTargetApproximation.Pi d ![0, q 1, q 2, 0] /
                KWTargetApproximation.boundaryModulus d ![0, q 1, q 2]) z) -
          Input2OrdinaryPhaseAlgebra139.Rc
              (KWTargetApproximation.Pr d ![0, q 1, q 2, 0] /
                KWTargetApproximation.boundaryModulus d ![0, q 1, q 2])
              (KWTargetApproximation.Pi d ![0, q 1, q 2, 0] /
                KWTargetApproximation.boundaryModulus d ![0, q 1, q 2])
            (Input2OrdinaryPhaseAlgebra139.Cm 0
              (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z)‖ ≤ eps * ‖z‖ := by
  obtain ⟨eta, heta, h⟩ :=
    Input2OrdinaryGaugedPotentialLimit139.ordinary_gauged_potential_limit d hs K hK hOrd eps heps
  refine ⟨eta, heta, fun q hq y hy hye z => ?_⟩
  have key : ∀ a b a' b' : ℝ, a = a' → b = b' →
      ‖y • KWPairConsumer330.potential d ![q 1, q 2, y] (Input2OrdinaryPhaseAlgebra139.Rc a b z) -
        Input2OrdinaryPhaseAlgebra139.Rc a b (Input2OrdinaryPhaseAlgebra139.Cm 0
          (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z)‖ ≤ eps * ‖z‖ →
      ‖y • KWPairConsumer330.potential d ![q 1, q 2, y] (Input2OrdinaryPhaseAlgebra139.Rc a' b' z) -
        Input2OrdinaryPhaseAlgebra139.Rc a' b' (Input2OrdinaryPhaseAlgebra139.Cm 0
          (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z)‖ ≤ eps * ‖z‖ := by
    rintro a b a' b' rfl rfl hab
    exact hab
  exact key _ _ _ _ (c_time d q) (s_time d q) (h q hq y hy hye z)

theorem Rc_sub (a b : ℝ) (z w : CValue) :
    Input2OrdinaryPhaseAlgebra139.Rc a b (z - w) =
      Input2OrdinaryPhaseAlgebra139.Rc a b z - Input2OrdinaryPhaseAlgebra139.Rc a b w := by
  refine Input2OrdinaryPhaseAlgebra139.cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_) <;>
    simp only [Input2OrdinaryPhaseAlgebra139.Rc_0, Input2OrdinaryPhaseAlgebra139.Rc_1,
      Input2OrdinaryPhaseAlgebra139.Rc_2, PiLp.sub_apply] <;> ring

theorem Rc_smul (a b t : ℝ) (z : CValue) :
    Input2OrdinaryPhaseAlgebra139.Rc a b (t • z) = t • Input2OrdinaryPhaseAlgebra139.Rc a b z := by
  refine Input2OrdinaryPhaseAlgebra139.cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_) <;>
    simp only [Input2OrdinaryPhaseAlgebra139.Rc_0, Input2OrdinaryPhaseAlgebra139.Rc_1,
      Input2OrdinaryPhaseAlgebra139.Rc_2, PiLp.smul_apply, Complex.real_smul] <;> ring

/-- `Rc a (-b)` is the adjoint of `Rc a b` on the original complex fibre. -/
theorem Rc_adj (a b : ℝ) (u v : CValue) :
    ⟪Input2OrdinaryPhaseAlgebra139.Rc a (-b) u, v⟫_ℂ =
      ⟪u, Input2OrdinaryPhaseAlgebra139.Rc a b v⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Input2OrdinaryPhaseAlgebra139.Rc_0, Input2OrdinaryPhaseAlgebra139.Rc_1,
    Input2OrdinaryPhaseAlgebra139.Rc_2, map_add, map_sub, map_mul, Complex.conj_ofReal,
    Complex.ofReal_neg, map_neg]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem Rc_adj' (a b : ℝ) (u v : CValue) :
    ⟪Input2OrdinaryPhaseAlgebra139.Rc a b u, v⟫_ℂ =
      ⟪u, Input2OrdinaryPhaseAlgebra139.Rc a (-b) v⟫_ℂ := by
  have h := Rc_adj a (-b) u v
  rwa [neg_neg] at h

/-- Algebraic rearrangement of the height-scaled remainder. -/
theorem decomp_alg (a b y : ℝ) (hy : y ≠ 0) (hab : a ^ 2 + b ^ 2 = 1) (S P m : CValue) :
    y • (S + Input2OrdinaryPhaseAlgebra139.Rc a (-b) P - y⁻¹ • m) =
      y • S + Input2OrdinaryPhaseAlgebra139.Rc a (-b)
        (y • P - Input2OrdinaryPhaseAlgebra139.Rc a b m) := by
  rw [Rc_sub, Rc_smul, Input2OrdinaryPhaseAlgebra139.R_inv_left a b hab m, smul_sub, smul_add,
    smul_smul, mul_inv_cancel₀ hy, one_smul, add_sub_assoc]

/-- The literal residue `M` is Hermitian: `M = -G₂ α` (765), `α` Hermitian, `α G₂ = -G₂ α`. -/
theorem M_herm (u v : CValue) :
    ⟪Input2OrdinaryPhaseAlgebra139.Cm 0 (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) u, v⟫_ℂ =
      ⟪u, Input2OrdinaryPhaseAlgebra139.Cm 0 (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) v⟫_ℂ := by
  have hM : ∀ z : CValue,
      Input2OrdinaryPhaseAlgebra139.Cm 0 (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z =
        -KWPairPrincipal314.principal 2 (Input2OrdinaryModelPolynomial141.alphaC z) := by
    intro z
    rw [Input2OrdinaryModelPolynomial141.alphaC, Input2OrdinaryModelPolynomial141.G2_sq, neg_neg]
  rw [hM, hM, inner_neg_left, inner_neg_right, KWPairPrincipal314.principal_skew, neg_neg,
    Input2OrdinaryModelPolynomial141.alpha_herm, Input2OrdinaryModelPolynomial141.alpha_G2,
    inner_neg_right]

open Input2OrdinaryModelPolynomial141 in
theorem Gr0_sq (x : Fin 8 → KWStaticKWAlgebra.Vec) : Gr 0 (Gr 0 x) = -x := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.neg_apply, neg_neg, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7]

open Input2OrdinaryModelPolynomial141 in
theorem Gr1_sq (x : Fin 8 → KWStaticKWAlgebra.Vec) : Gr 1 (Gr 1 x) = -x := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.neg_apply, neg_neg, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7]

theorem G0_sq (z : CValue) :
    KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 0 z) = -z := by
  simp only [Input2OrdinaryModelPolynomial141.G_eq, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify, Gr0_sq, Input2OrdinaryModelPolynomial141.complexify_neg,
    Input2OrdinaryModelPolynomial141.complexify_slots]

theorem G1_sq (z : CValue) :
    KWPairPrincipal314.principal 1 (KWPairPrincipal314.principal 1 z) = -z := by
  simp only [Input2OrdinaryModelPolynomial141.G_eq, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify, Gr1_sq, Input2OrdinaryModelPolynomial141.complexify_neg,
    Input2OrdinaryModelPolynomial141.complexify_slots]

theorem G_sq (j : Fin 3) (z : CValue) :
    KWPairPrincipal314.principal j (KWPairPrincipal314.principal j z) = -z := by
  fin_cases j
  · exact G0_sq z
  · exact G1_sq z
  · exact Input2OrdinaryModelPolynomial141.G2_sq z

theorem complexify_add (a a' b b' : Fin 8 → KWStaticKWAlgebra.Vec) :
    KWPairPrincipal314.complexify (a + a') (b + b') =
      KWPairPrincipal314.complexify a b + KWPairPrincipal314.complexify a' b' := by
  apply PiLp.ext
  intro rk
  simp only [KWPairPrincipal314.complexify, PiLp.add_apply, Pi.add_apply, Complex.ofReal_add]
  ring

/-- Additivity of the literal principal maps (technique of accepted 777 ORD-ACTION). -/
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
    KWPairPrincipal314.principal_real_symbol, hre, him, hm, hm, complexify_add]

theorem principal_sub (j : Fin 3) (u v : CValue) :
    KWPairPrincipal314.principal j (u - v) =
      KWPairPrincipal314.principal j u - KWPairPrincipal314.principal j v := by
  have h := principal_add j (u - v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Each literal principal map is an isometry (skew with square `-1`). -/
theorem principal_norm (j : Fin 3) (u : CValue) :
    ‖KWPairPrincipal314.principal j u‖ = ‖u‖ := by
  have h1 : ⟪KWPairPrincipal314.principal j u, KWPairPrincipal314.principal j u⟫_ℂ =
      ⟪u, u⟫_ℂ := by
    rw [KWPairPrincipal314.principal_skew, G_sq, inner_neg_right, neg_neg]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖KWPairPrincipal314.principal j u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem principal_continuous (j : Fin 3) : Continuous (KWPairPrincipal314.principal j) :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (KWPairPrincipal314.principal j) (principal_add j)) 1
    (fun u => by simp only [AddMonoidHom.mk'_apply, principal_norm, one_mul, le_refl])

theorem Rc_continuous :
    Continuous (fun p : ℝ × ℝ × CValue => Input2OrdinaryPhaseAlgebra139.Rc p.1 p.2.1 p.2.2) := by
  apply (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2)
    (β := fun _ : Fin 8 × Fin 3 => ℂ)).symm.continuous.comp
  apply continuous_pi
  intro rk
  have hz : ∀ i, Continuous fun p : ℝ × ℝ × CValue => p.2.2 i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) i).continuous.comp
      (continuous_snd.comp continuous_snd)
  have hc : Continuous fun p : ℝ × ℝ × CValue => (p.1 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hs : Continuous fun p : ℝ × ℝ × CValue => (p.2.1 : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)
  show Continuous fun p : ℝ × ℝ × CValue =>
    (if rk.2 = 0 then p.2.2 rk
     else if rk.2 = 1 then (p.1 : ℂ) * p.2.2 (rk.1, 1) - (p.2.1 : ℂ) * p.2.2 (rk.1, 2)
     else (p.2.1 : ℂ) * p.2.2 (rk.1, 1) + (p.1 : ℂ) * p.2.2 (rk.1, 2))
  split_ifs
  · exact hz rk
  · exact (hc.mul (hz _)).sub (hs.mul (hz _))
  · exact (hs.mul (hz _)).add (hc.mul (hz _))

theorem Rc_continuousAt {α : Type*} [TopologicalSpace α] {f g : α → ℝ} {h : α → CValue}
    {a : α} (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hh : ContinuousAt h a) :
    ContinuousAt (fun t => Input2OrdinaryPhaseAlgebra139.Rc (f t) (g t) (h t)) a :=
  Rc_continuous.continuousAt.comp (f := fun t => (f t, g t, h t)) (hf.prodMk (hg.prodMk hh))

theorem Jc_continuous : Continuous (fun z : CValue => Input2OrdinaryPhaseDifferential142.Jc z) := by
  apply (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2)
    (β := fun _ : Fin 8 × Fin 3 => ℂ)).symm.continuous.comp
  apply continuous_pi
  intro rk
  have hz : ∀ i, Continuous fun z : CValue => z i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) i).continuous
  show Continuous fun z : CValue =>
    (if rk.2 = 0 then 0 else if rk.2 = 1 then -z (rk.1, 2) else z (rk.1, 1))
  split_ifs
  · exact continuous_const
  · exact (hz _).neg
  · exact hz _

open KWStaticKWAlgebra in
theorem M_continuous :
    Continuous (fun z : CValue =>
      Input2OrdinaryPhaseAlgebra139.Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z) := by
  have hc : Continuous fun z : CValue =>
      ((((0 : Fields), staticPhi 1 1 0 ![0, 0, 1]) : Fields × Fields), z) :=
    continuous_const.prodMk continuous_id
  have h := Input2ZeroJetPotentialContinuity070.continuous_zero_jet_formula.comp hc
  exact h

theorem cast_smul (r : ℝ) (z : CValue) : (r : ℂ) • z = r • z :=
  algebraMap_smul (A := ℂ) r z

theorem ordinary_full_remainder
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d) :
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
  (∀ x : Fin 3 → ℝ, 0 < B x → 0 < x 2 → ∀ z w : CValue,
    ⟪WN x z, w⟫_ℂ = ⟪z, WN x w⟫_ℂ) ∧
  (∀ x : Fin 3 → ℝ, 0 < B x → 0 < x 2 → ∀ z : CValue,
    ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => WN p.1 p.2) (x, z)) ∧
  (∀ K : Set KWTargetApproximation.BoundaryPoint, IsCompact K →
    K ⊆ KWTargetBoundary.ordinaryBoundary d →
    ∀ eps : ℝ, 0 < eps → ∃ eta : ℝ, 0 < eta ∧
      ∀ q : KWTargetApproximation.BoundaryPoint, q ∈ K →
        ∀ y : ℝ, 0 < y → y < eta → ∀ z : CValue,
          ‖y • WN ![q 1, q 2, y] z‖ ≤ eps * ‖z‖) := by
  intro B c s R Ri G M X WN
  obtain ⟨hreg, -⟩ := Input2OrdinaryPhaseRegularity142.ordinary_phase_regularity d
  obtain ⟨hdiff, hdiffK⟩ := Input2OrdinaryPhaseDifferential142.ordinary_phase_differential d
  have hMherm : ∀ u v : CValue, ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ := fun u v => M_herm u v
  refine ⟨?_, ?_, ?_⟩
  · -- Hermitian
    intro x hB _ z w
    have hD := hdiff x hB
    have h1 : ⟪∑ j : Fin 3, G j (X x j z), w⟫_ℂ = ⟪z, ∑ j : Fin 3, G j (X x j w)⟫_ℂ := by
      rw [sum_inner, inner_sum]
      exact Finset.sum_congr rfl fun j _ => hD.2.2.2.2 j z w
    have h2 : ⟪Ri x (KWPairConsumer330.potential d x (R x z)), w⟫_ℂ =
        ⟪z, Ri x (KWPairConsumer330.potential d x (R x w))⟫_ℂ := by
      show ⟪Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
          (KWPairConsumer330.potential d x (Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x) z)), w⟫_ℂ =
        ⟪z, Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
          (KWPairConsumer330.potential d x (Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x) w))⟫_ℂ
      rw [Rc_adj, Input2PotentialFiniteApplication449.original_application, Rc_adj']
    have h3 : ⟪(x 2)⁻¹ • M z, w⟫_ℂ = ⟪z, (x 2)⁻¹ • M w⟫_ℂ := by
      rw [← cast_smul, ← cast_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hMherm]
    show ⟪(∑ j : Fin 3, G j (X x j z)) + Ri x (KWPairConsumer330.potential d x (R x z)) -
        (x 2)⁻¹ • M z, w⟫_ℂ =
      ⟪z, (∑ j : Fin 3, G j (X x j w)) + Ri x (KWPairConsumer330.potential d x (R x w)) -
        (x 2)⁻¹ • M w⟫_ℂ
    rw [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, h1, h2, h3]
  · -- joint continuity
    intro x hB hy z
    have hBc : Continuous B := by
      have h0 : Continuous (fun p : Fin 3 → ℝ =>
          Real.sqrt ((p 0 ^ 2 - p 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * p 0 * p 1) ^ 2)) :=
        Real.continuous_sqrt.comp (by fun_prop)
      exact h0.congr (fun p => (Input2OrdinaryPhaseRegularity142.B_spatial d p).symm)
    have hU : {p : Fin 3 → ℝ | 0 < B p} ∈ nhds x :=
      (hBc.isOpen_preimage _ isOpen_Ioi).mem_nhds hB
    obtain ⟨hc2, hs2, -, -, -, -⟩ := hreg x hB
    have hcx : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => c p.1) (x, z) := by
      have h := ContinuousAt.comp (g := c) (f := Prod.fst) (x := (x, z)) hc2.continuousAt
        continuous_fst.continuousAt
      exact h
    have hsx : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => s p.1) (x, z) := by
      have h := ContinuousAt.comp (g := s) (f := Prod.fst) (x := (x, z)) hs2.continuousAt
        continuous_fst.continuousAt
      exact h
    have hdc : ∀ v : Fin 3 → ℝ,
        ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => fderiv ℝ c p.1 v) (x, z) := by
      intro v
      have hf1 : ContinuousAt (fderiv ℝ c) x :=
        (hc2.fderiv_right (m := 1) (by norm_num)).continuousAt
      have hf2 : ContinuousAt (fun q : Fin 3 → ℝ => fderiv ℝ c q v) x := by
        have h := ContinuousAt.comp (g := ContinuousLinearMap.apply ℝ ℝ v) (f := fderiv ℝ c)
          (x := x) (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt hf1
        exact h
      have h := ContinuousAt.comp (g := fun q : Fin 3 → ℝ => fderiv ℝ c q v) (f := Prod.fst)
        (x := (x, z)) hf2 continuous_fst.continuousAt
      exact h
    have hds : ∀ v : Fin 3 → ℝ,
        ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => fderiv ℝ s p.1 v) (x, z) := by
      intro v
      have hf1 : ContinuousAt (fderiv ℝ s) x :=
        (hs2.fderiv_right (m := 1) (by norm_num)).continuousAt
      have hf2 : ContinuousAt (fun q : Fin 3 → ℝ => fderiv ℝ s q v) x := by
        have h := ContinuousAt.comp (g := ContinuousLinearMap.apply ℝ ℝ v) (f := fderiv ℝ s)
          (x := x) (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt hf1
        exact h
      have h := ContinuousAt.comp (g := fun q : Fin 3 → ℝ => fderiv ℝ s q v) (f := Prod.fst)
        (x := (x, z)) hf2 continuous_fst.continuousAt
      exact h
    have hterm : ∀ j : Fin 3, ContinuousAt (fun p : (Fin 3 → ℝ) × CValue =>
        G j (((c p.1 * fderiv ℝ s p.1 (Pi.single j 1) -
          s p.1 * fderiv ℝ c p.1 (Pi.single j 1) : ℝ) : ℂ) •
            Input2OrdinaryPhaseDifferential142.Jc p.2)) (x, z) := by
      intro j
      exact (principal_continuous j).continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          ((hcx.mul (hds _)).sub (hsx.mul (hdc _)))).smul
          (Jc_continuous.continuousAt.comp continuous_snd.continuousAt))
    have hS : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue =>
        ∑ j : Fin 3, G j (X p.1 j p.2)) (x, z) := by
      have hsum : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => ∑ j : Fin 3,
          G j (((c p.1 * fderiv ℝ s p.1 (Pi.single j 1) -
            s p.1 * fderiv ℝ c p.1 (Pi.single j 1) : ℝ) : ℂ) •
              Input2OrdinaryPhaseDifferential142.Jc p.2)) (x, z) := by
        simp only [Fin.sum_univ_three]
        exact ((hterm 0).add (hterm 1)).add (hterm 2)
      refine hsum.congr ?_
      filter_upwards [(continuous_fst.continuousAt (x := (x, z))).preimage_mem_nhds hU]
        with p hp
      exact Finset.sum_congr rfl fun j _ => congrArg (G j) ((hdiff p.1 hp).1 j p.2).symm
    have hV : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue =>
        Ri p.1 (KWPairConsumer330.potential d p.1 (R p.1 p.2))) (x, z) := by
      have hR : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => R p.1 p.2) (x, z) :=
        Rc_continuousAt hcx hsx continuous_snd.continuousAt
      have hO : IsOpen {q : (Fin 3 → ℝ) × CValue | 0 < q.1 2} :=
        isOpen_lt continuous_const ((continuous_apply 2).comp continuous_fst)
      have hP : ContinuousAt (fun q : (Fin 3 → ℝ) × CValue =>
          KWPairConsumer330.potential d q.1 q.2) (x, R x z) :=
        (Input2PotentialJointContinuity070.potential_continuousOn d hs.1).continuousAt
          (hO.mem_nhds hy)
      have hVR : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue =>
          KWPairConsumer330.potential d p.1 (R p.1 p.2)) (x, z) :=
        by
          have h := ContinuousAt.comp
            (g := fun q : (Fin 3 → ℝ) × CValue => KWPairConsumer330.potential d q.1 q.2)
            (f := fun p : (Fin 3 → ℝ) × CValue => (p.1, R p.1 p.2)) (x := (x, z)) hP
            ((continuous_fst.continuousAt (x := (x, z))).prodMk hR)
          exact h
      exact Rc_continuousAt hcx hsx.neg hVR
    have hT : ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => (p.1 2)⁻¹ • M p.2) (x, z) :=
      ((((continuous_apply 2).comp continuous_fst).continuousAt (x := (x, z))).inv₀
        (ne_of_gt hy)).smul (M_continuous.comp continuous_snd).continuousAt
    show ContinuousAt (fun p : (Fin 3 → ℝ) × CValue =>
      (∑ j : Fin 3, G j (X p.1 j p.2)) + Ri p.1 (KWPairConsumer330.potential d p.1 (R p.1 p.2)) -
        (p.1 2)⁻¹ • M p.2) (x, z)
    exact (hS.add hV).sub hT
  · -- height smallness
    intro K hK hKord eps heps
    have hScpt : IsCompact ((fun p : (Fin 3 → ℝ) × ℝ => (![p.1 1, p.1 2, p.2] : Fin 3 → ℝ)) ''
        (K ×ˢ Icc 0 1)) := by
      refine (hK.prod isCompact_Icc).image ?_
      apply continuous_pi
      intro i
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
      · exact continuous_snd
    have hSpos : ∀ x ∈ ((fun p : (Fin 3 → ℝ) × ℝ => (![p.1 1, p.1 2, p.2] : Fin 3 → ℝ)) ''
        (K ×ˢ Icc 0 1)), 0 < B x := by
      rintro x ⟨⟨q, t⟩, ⟨hq, -⟩, rfl⟩
      have h := hKord hq
      have h' : 0 < KWTargetApproximation.boundaryModulus d ![0, q 1, q 2] := by
        rw [← modulus_time]
        exact h
      exact h'
    obtain ⟨L, hL0, hL⟩ := hdiffK _ hScpt hSpos
    obtain ⟨eta1, heta1, hpot⟩ := pot768 d hs K hK hKord (eps / 2) (half_pos heps)
    have hden : 0 < 3 * L + 1 := by positivity
    refine ⟨min (min eta1 1) (eps / (2 * (3 * L + 1))), ?_, ?_⟩
    · have : 0 < eps / (2 * (3 * L + 1)) := by positivity
      exact lt_min (lt_min heta1 one_pos) this
    intro q hq y hy0 hyeta z
    have hy1 : y < eta1 := lt_of_lt_of_le hyeta ((min_le_left _ _).trans (min_le_left _ _))
    have hy2 : y < 1 := lt_of_lt_of_le hyeta ((min_le_left _ _).trans (min_le_right _ _))
    have hy3 : y < eps / (2 * (3 * L + 1)) := lt_of_lt_of_le hyeta (min_le_right _ _)
    have hxS : (![q 1, q 2, y] : Fin 3 → ℝ) ∈
        ((fun p : (Fin 3 → ℝ) × ℝ => (![p.1 1, p.1 2, p.2] : Fin 3 → ℝ)) '' (K ×ˢ Icc 0 1)) :=
      Set.mem_image_of_mem (fun p : (Fin 3 → ℝ) × ℝ => (![p.1 1, p.1 2, p.2] : Fin 3 → ℝ))
        (show (q, y) ∈ K ×ˢ Icc (0 : ℝ) 1 from ⟨hq, hy0.le, hy2.le⟩)
    have hBx : 0 < B ![q 1, q 2, y] := hSpos _ hxS
    obtain ⟨-, -, hcs, -, -, -⟩ := hreg _ hBx
    have hdec : y • WN ![q 1, q 2, y] z =
        y • (∑ j : Fin 3, G j (X ![q 1, q 2, y] j z)) +
          Ri ![q 1, q 2, y] (y • KWPairConsumer330.potential d ![q 1, q 2, y] (R ![q 1, q 2, y] z) -
            R ![q 1, q 2, y] (M z)) :=
      decomp_alg (c ![q 1, q 2, y]) (s ![q 1, q 2, y]) y (ne_of_gt hy0) hcs
        (∑ j : Fin 3, G j (X ![q 1, q 2, y] j z))
        (KWPairConsumer330.potential d ![q 1, q 2, y] (R ![q 1, q 2, y] z)) (M z)
    have hu : ‖y • KWPairConsumer330.potential d ![q 1, q 2, y] (R ![q 1, q 2, y] z) -
        R ![q 1, q 2, y] (M z)‖ ≤ eps / 2 * ‖z‖ := hpot q hq y hy0 hy1 z
    have hRi : ‖Ri ![q 1, q 2, y] (y • KWPairConsumer330.potential d ![q 1, q 2, y]
        (R ![q 1, q 2, y] z) - R ![q 1, q 2, y] (M z))‖ =
        ‖y • KWPairConsumer330.potential d ![q 1, q 2, y] (R ![q 1, q 2, y] z) -
          R ![q 1, q 2, y] (M z)‖ :=
      Input2OrdinaryPhaseAlgebra139.norm_R _ _ (by rw [neg_sq]; exact hcs) _
    have hsum : ‖∑ j : Fin 3, G j (X ![q 1, q 2, y] j z)‖ ≤ 3 * L * ‖z‖ := by
      calc ‖∑ j : Fin 3, G j (X ![q 1, q 2, y] j z)‖
          ≤ ∑ j : Fin 3, ‖G j (X ![q 1, q 2, y] j z)‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, ‖X ![q 1, q 2, y] j z‖ :=
          Finset.sum_congr rfl fun j _ => principal_norm j _
        _ ≤ ∑ _j : Fin 3, L * ‖z‖ := Finset.sum_le_sum fun j _ => hL _ hxS j z
        _ = 3 * L * ‖z‖ := by rw [Fin.sum_univ_three]; ring
    have hδ : eps / (2 * (3 * L + 1)) * (3 * L + 1) = eps / 2 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have h3L : y * (3 * L) ≤ eps / 2 := by
      have h1 : y * (3 * L + 1) ≤ eps / (2 * (3 * L + 1)) * (3 * L + 1) :=
        mul_le_mul_of_nonneg_right hy3.le hden.le
      nlinarith [h1, hδ, hy0, hL0]
    have hSb : ‖y • ∑ j : Fin 3, G j (X ![q 1, q 2, y] j z)‖ ≤ eps / 2 * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy0]
      calc y * ‖∑ j : Fin 3, G j (X ![q 1, q 2, y] j z)‖ ≤ y * (3 * L * ‖z‖) :=
            mul_le_mul_of_nonneg_left hsum hy0.le
        _ = (y * (3 * L)) * ‖z‖ := by ring
        _ ≤ eps / 2 * ‖z‖ := mul_le_mul_of_nonneg_right h3L (norm_nonneg z)
    calc ‖y • WN ![q 1, q 2, y] z‖
        = ‖y • (∑ j : Fin 3, G j (X ![q 1, q 2, y] j z)) +
          Ri ![q 1, q 2, y] (y • KWPairConsumer330.potential d ![q 1, q 2, y]
            (R ![q 1, q 2, y] z) - R ![q 1, q 2, y] (M z))‖ := congrArg norm hdec
      _ ≤ ‖y • (∑ j : Fin 3, G j (X ![q 1, q 2, y] j z))‖ +
          ‖Ri ![q 1, q 2, y] (y • KWPairConsumer330.potential d ![q 1, q 2, y]
            (R ![q 1, q 2, y] z) - R ![q 1, q 2, y] (M z))‖ := norm_add_le _ _
      _ ≤ eps / 2 * ‖z‖ + eps / 2 * ‖z‖ := by rw [hRi]; exact add_le_add hSb hu
      _ = eps * ‖z‖ := by ring
end Input2OrdinaryFullRemainder143
