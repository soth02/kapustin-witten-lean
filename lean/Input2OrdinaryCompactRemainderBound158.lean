import Input2OrdinaryFullRemainder143
set_option autoImplicit false
open Set KWSzaHtail258
open scoped BigOperators InnerProductSpace
namespace Input2OrdinaryCompactRemainderBound158

/-! Port of accepted Written 415 (PROOF.md:105-121), bounded-coefficient step.
Linearity comes from the all-pairs Hermitian identity of accepted 784 and nondegeneracy of
the original conjugate-first inner product; the uniform bound comes from 784's joint
continuity on the compact product `K × closedBall 0 1`. -/

/-- An all-pairs Hermitian map on the original complex fibre respects subtraction. -/
theorem herm_sub (W : CValue → CValue) (hW : ∀ z w : CValue, ⟪W z, w⟫_ℂ = ⟪z, W w⟫_ℂ)
    (z w : CValue) : W (z - w) = W z - W w := by
  refine ext_inner_right ℂ fun v => ?_
  rw [hW, inner_sub_left, inner_sub_left, hW, hW]

/-- An all-pairs Hermitian map is homogeneous for real scalars. -/
theorem herm_smul (W : CValue → CValue) (hW : ∀ z w : CValue, ⟪W z, w⟫_ℂ = ⟪z, W w⟫_ℂ)
    (t : ℝ) (z : CValue) : W (t • z) = t • W z := by
  refine ext_inner_right ℂ fun v => ?_
  rw [hW, ← Input2OrdinaryFullRemainder143.cast_smul, ← Input2OrdinaryFullRemainder143.cast_smul,
    inner_smul_left, inner_smul_left, hW]

theorem compact_remainder_bound
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) :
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
  (∀ x ∈ K, 0 < B x ∧ 0 < x 2) →
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x ∈ K, ∀ z : CValue, ‖WN x z‖ ≤ L * ‖z‖) ∧
      (∀ x ∈ K, ∀ z w : CValue, WN x (z - w) = WN x z - WN x w) := by
  intro B c s R Ri G M X WN hpos
  have H : (∀ x : Fin 3 → ℝ, 0 < B x → 0 < x 2 → ∀ z w : CValue,
        ⟪WN x z, w⟫_ℂ = ⟪z, WN x w⟫_ℂ) ∧
      (∀ x : Fin 3 → ℝ, 0 < B x → 0 < x 2 → ∀ z : CValue,
        ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => WN p.1 p.2) (x, z)) ∧
      (∀ K : Set KWTargetApproximation.BoundaryPoint, IsCompact K →
        K ⊆ KWTargetBoundary.ordinaryBoundary d →
        ∀ eps : ℝ, 0 < eps → ∃ eta : ℝ, 0 < eta ∧
          ∀ q : KWTargetApproximation.BoundaryPoint, q ∈ K →
            ∀ y : ℝ, 0 < y → y < eta → ∀ z : CValue,
              ‖y • WN ![q 1, q 2, y] z‖ ≤ eps * ‖z‖) :=
    Input2OrdinaryFullRemainder143.ordinary_full_remainder d hs
  obtain ⟨hherm, hcont, -⟩ := H
  have hsub : ∀ x ∈ K, ∀ z w : CValue, WN x (z - w) = WN x z - WN x w := fun x hx z w =>
    herm_sub (WN x) (hherm x (hpos x hx).1 (hpos x hx).2) z w
  have hcK : ContinuousOn (fun p : (Fin 3 → ℝ) × CValue => WN p.1 p.2)
      (K ×ˢ Metric.closedBall (0 : CValue) 1) := by
    intro p hp
    exact (hcont p.1 (hpos p.1 hp.1).1 (hpos p.1 hp.1).2 p.2).continuousWithinAt
  obtain ⟨C, hC⟩ :=
    (hK.prod (isCompact_closedBall (0 : CValue) 1)).exists_bound_of_continuousOn hcK
  refine ⟨max C 0, le_max_right _ _, ?_, hsub⟩
  intro x hx z
  by_cases hz : z = 0
  · subst hz
    have h0 : WN x 0 = 0 := by
      have h00 := hsub x hx 0 0
      rwa [sub_self, sub_self] at h00
    rw [h0, norm_zero, mul_zero]
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hu1 : ‖z‖⁻¹ • z ∈ Metric.closedBall (0 : CValue) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnz]
    have hzu : ‖z‖ • (‖z‖⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hnz, one_smul]
    have hWz := herm_smul (WN x) (hherm x (hpos x hx).1 (hpos x hx).2) ‖z‖ (‖z‖⁻¹ • z)
    rw [hzu] at hWz
    have hb : ‖WN x (‖z‖⁻¹ • z)‖ ≤ C := hC (x, ‖z‖⁻¹ • z) (Set.mk_mem_prod hx hu1)
    calc ‖WN x z‖ = ‖z‖ * ‖WN x (‖z‖⁻¹ • z)‖ := by rw [hWz, norm_smul, norm_norm]
      _ ≤ ‖z‖ * max C 0 := mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (norm_nonneg _)
      _ = max C 0 * ‖z‖ := mul_comm _ _

end Input2OrdinaryCompactRemainderBound158
