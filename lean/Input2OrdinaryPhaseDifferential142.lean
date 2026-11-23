import Input2OrdinaryPhaseRegularity142
import Input2OrdinaryPhaseAlgebra139
set_option autoImplicit false
open Set KWSzaHtail258
open scoped InnerProductSpace
namespace Input2OrdinaryPhaseDifferential142

/-! Signed logarithmic derivative of the colour phase `Rc (c x) (s x)` on the literal
complex fibre. `Jc` is the skeleton's `J`, verbatim as a declaration; `Qc` and `Ac` are the
colour-(1,2) and colour-0 projections, so `Rc c s = c • Qc + s • Jc + Ac` is affine in
`(c, s)` and the actual Fréchet derivative is computed from that identity. -/

/-- The skeleton's colour generator `J`, verbatim as a declaration. -/
noncomputable def Jc (z : CValue) : CValue := fun rk =>
    if rk.2 = 0 then 0
    else if rk.2 = 1 then -z (rk.1, 2)
    else z (rk.1, 1)

/-- Projection onto the colour-(1,2) slots. -/
noncomputable def Qc (z : CValue) : CValue := fun rk => if rk.2 = 0 then 0 else z rk

/-- Projection onto the colour-0 slot. -/
noncomputable def Ac (z : CValue) : CValue := fun rk => if rk.2 = 0 then z rk else 0

theorem Jc_0 (z : CValue) (r : Fin 8) : Jc z (r, 0) = 0 := rfl
theorem Jc_1 (z : CValue) (r : Fin 8) : Jc z (r, 1) = -z (r, 2) := rfl
theorem Jc_2 (z : CValue) (r : Fin 8) : Jc z (r, 2) = z (r, 1) := rfl
theorem Qc_0 (z : CValue) (r : Fin 8) : Qc z (r, 0) = 0 := rfl
theorem Qc_1 (z : CValue) (r : Fin 8) : Qc z (r, 1) = z (r, 1) := rfl
theorem Qc_2 (z : CValue) (r : Fin 8) : Qc z (r, 2) = z (r, 2) := rfl
theorem Ac_0 (z : CValue) (r : Fin 8) : Ac z (r, 0) = z (r, 0) := rfl
theorem Ac_1 (z : CValue) (r : Fin 8) : Ac z (r, 1) = 0 := rfl
theorem Ac_2 (z : CValue) (r : Fin 8) : Ac z (r, 2) = 0 := rfl

/-- `Rc c s` is affine in the real pair `(c, s)`; no unit-circle premise. -/
theorem Rc_decomp (c s : ℝ) (z : CValue) :
    Input2OrdinaryPhaseAlgebra139.Rc c s z = c • Qc z + s • Jc z + Ac z := by
  refine Input2OrdinaryPhaseAlgebra139.cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_)
  · rw [Input2OrdinaryPhaseAlgebra139.Rc_0]
    show z (r, 0) = c • Qc z (r, 0) + s • Jc z (r, 0) + Ac z (r, 0)
    simp only [Qc_0, Jc_0, Ac_0, smul_zero, zero_add]
  · rw [Input2OrdinaryPhaseAlgebra139.Rc_1]
    show _ = c • Qc z (r, 1) + s • Jc z (r, 1) + Ac z (r, 1)
    simp only [Qc_1, Jc_1, Ac_1, Complex.real_smul]
    ring
  · rw [Input2OrdinaryPhaseAlgebra139.Rc_2]
    show _ = c • Qc z (r, 2) + s • Jc z (r, 2) + Ac z (r, 2)
    simp only [Qc_2, Jc_2, Ac_2, Complex.real_smul]
    ring

/-- The actual Fréchet derivative of `p ↦ Rc (c p) (s p) z`, for differentiable `c, s`. -/
theorem fderiv_Rc_apply (c s : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (z : CValue)
    (hc : DifferentiableAt ℝ c x) (hs : DifferentiableAt ℝ s x) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun p : Fin 3 → ℝ => Input2OrdinaryPhaseAlgebra139.Rc (c p) (s p) z) x v =
      fderiv ℝ c x v • Qc z + fderiv ℝ s x v • Jc z := by
  have h : (fun p : Fin 3 → ℝ => Input2OrdinaryPhaseAlgebra139.Rc (c p) (s p) z) =
      fun p => c p • Qc z + s p • Jc z + Ac z := by
    funext p
    exact Rc_decomp (c p) (s p) z
  have hd : HasFDerivAt (fun p : Fin 3 → ℝ => c p • Qc z + s p • Jc z + Ac z)
      ((fderiv ℝ c x).smulRight (Qc z) + (fderiv ℝ s x).smulRight (Jc z) + 0) x :=
    ((hc.hasFDerivAt.smul_const (Qc z)).add (hs.hasFDerivAt.smul_const (Jc z))).add
      (hasFDerivAt_const (Ac z) x)
  rw [h, hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.zero_apply, add_zero]

/-- Inverse phase times the derivative, from the tangency identity alone. -/
theorem X_formula (c s a b : ℝ) (htan : c * a + s * b = 0) (z : CValue) :
    Input2OrdinaryPhaseAlgebra139.Rc c (-s) (a • Qc z + b • Jc z) =
      ((c * b - s * a : ℝ) : ℂ) • Jc z := by
  have hC : (c : ℂ) * a + (s : ℂ) * b = 0 := by exact_mod_cast htan
  refine Input2OrdinaryPhaseAlgebra139.cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_)
  · rw [Input2OrdinaryPhaseAlgebra139.Rc_0]
    show a • Qc z (r, 0) + b • Jc z (r, 0) = ((c * b - s * a : ℝ) : ℂ) * Jc z (r, 0)
    simp only [Qc_0, Jc_0, smul_zero, add_zero, mul_zero]
  · rw [Input2OrdinaryPhaseAlgebra139.Rc_1]
    show (c : ℂ) * (a • Qc z (r, 1) + b • Jc z (r, 1)) -
        ((-s : ℝ) : ℂ) * (a • Qc z (r, 2) + b • Jc z (r, 2)) =
      ((c * b - s * a : ℝ) : ℂ) * Jc z (r, 1)
    simp only [Qc_1, Qc_2, Jc_1, Jc_2, Complex.real_smul]
    push_cast
    linear_combination z (r, 1) * hC
  · rw [Input2OrdinaryPhaseAlgebra139.Rc_2]
    show ((-s : ℝ) : ℂ) * (a • Qc z (r, 1) + b • Jc z (r, 1)) +
        (c : ℂ) * (a • Qc z (r, 2) + b • Jc z (r, 2)) =
      ((c * b - s * a : ℝ) : ℂ) * Jc z (r, 2)
    simp only [Qc_1, Qc_2, Jc_1, Jc_2, Complex.real_smul]
    push_cast
    linear_combination z (r, 2) * hC

/-- `Jc` is skew for the conjugate-first Hermitian inner product. -/
theorem Jc_skew (z w : CValue) : ⟪Jc z, w⟫_ℂ = -⟪z, Jc w⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Jc_0, Jc_1, Jc_2,
    RCLike.inner_apply', map_neg, map_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem smulJ_skew (t : ℝ) (z w : CValue) :
    ⟪(t : ℂ) • Jc z, w⟫_ℂ = -⟪z, (t : ℂ) • Jc w⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Jc_skew]
  ring

theorem Jc_norm_le (z : CValue) : ‖Jc z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [Fin.sum_univ_three, Jc_0, Jc_1, Jc_2, norm_neg, norm_zero]
  nlinarith [sq_nonneg ‖z (r, 0)‖]

theorem norm_smulJ_le (t : ℝ) (z : CValue) : ‖(t : ℂ) • Jc z‖ ≤ |t| * ‖z‖ := by
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Jc_norm_le z) (abs_nonneg t)

/-- Real form of `t • Jc` on one colour vector. -/
noncomputable def tJ (t : ℝ) (v : KWStaticKWAlgebra.Vec) : KWStaticKWAlgebra.Vec :=
  ![0, -(t * v 2), t * v 1]

theorem reSlots_tJ (t : ℝ) (z : CValue) :
    KWPairPrincipal314.reSlots ((t : ℂ) • Jc z) =
      fun r => tJ t (KWPairPrincipal314.reSlots z r) := by
  funext r
  refine Input2OrdinaryPhaseAlgebra139.vec3_ext ?_ ?_ ?_
  · show ((t : ℂ) * Jc z (r, 0)).re = 0
    rw [Jc_0]
    simp
  · show ((t : ℂ) * Jc z (r, 1)).re = -(t * (z (r, 2)).re)
    rw [Jc_1]
    simp [Complex.mul_re]
  · show ((t : ℂ) * Jc z (r, 2)).re = t * (z (r, 1)).re
    rw [Jc_2]
    simp [Complex.mul_re]

theorem imSlots_tJ (t : ℝ) (z : CValue) :
    KWPairPrincipal314.imSlots ((t : ℂ) • Jc z) =
      fun r => tJ t (KWPairPrincipal314.imSlots z r) := by
  funext r
  refine Input2OrdinaryPhaseAlgebra139.vec3_ext ?_ ?_ ?_
  · show ((t : ℂ) * Jc z (r, 0)).im = 0
    rw [Jc_0]
    simp
  · show ((t : ℂ) * Jc z (r, 1)).im = -(t * (z (r, 2)).im)
    rw [Jc_1]
    simp [Complex.mul_im]
  · show ((t : ℂ) * Jc z (r, 2)).im = t * (z (r, 1)).im
    rw [Jc_2]
    simp [Complex.mul_im]

/-- Real coefficient matrices mix rows only, so they commute with the colour generator. -/
theorem matrixAction_tJ (t : ℝ) (M : KWA3TransverseSymmetry.CoefficientMatrix)
    (v : Fin 8 → KWStaticKWAlgebra.Vec) :
    KWA3TransverseSymmetry.matrixAction M (fun r => tJ t (v r)) =
      fun r => tJ t (KWA3TransverseSymmetry.matrixAction M v r) := by
  funext r
  refine Input2OrdinaryPhaseAlgebra139.vec3_ext ?_ ?_ ?_
  · show ∑ x, M r x * (0 : ℝ) = 0
    simp
  · show ∑ x, M r x * (-(t * v x 2)) = -(t * ∑ x, M r x * v x 2)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · show ∑ x, M r x * (t * v x 1) = t * ∑ x, M r x * v x 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem complexify_tJ (t : ℝ) (a b : Fin 8 → KWStaticKWAlgebra.Vec) :
    KWPairPrincipal314.complexify (fun r => tJ t (a r)) (fun r => tJ t (b r)) =
      (t : ℂ) • Jc (KWPairPrincipal314.complexify a b) := by
  refine Input2OrdinaryPhaseAlgebra139.cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_)
  · show ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) =
      (t : ℂ) * Jc (KWPairPrincipal314.complexify a b) (r, 0)
    rw [Jc_0]
    simp
  · show ((-(t * a r 2) : ℝ) : ℂ) + Complex.I * ((-(t * b r 2) : ℝ) : ℂ) =
      (t : ℂ) * Jc (KWPairPrincipal314.complexify a b) (r, 1)
    rw [Jc_1]
    show _ = (t : ℂ) * -((a r 2 : ℂ) + Complex.I * (b r 2 : ℂ))
    push_cast
    ring
  · show ((t * a r 1 : ℝ) : ℂ) + Complex.I * ((t * b r 1 : ℝ) : ℂ) =
      (t : ℂ) * Jc (KWPairPrincipal314.complexify a b) (r, 2)
    rw [Jc_2]
    show _ = (t : ℂ) * ((a r 1 : ℂ) + Complex.I * (b r 1 : ℂ))
    push_cast
    ring

/-- The actual principal symbol commutes with every real multiple of `Jc`. -/
theorem principal_tJ (j : Fin 3) (t : ℝ) (z : CValue) :
    KWPairPrincipal314.principal j ((t : ℂ) • Jc z) =
      (t : ℂ) • Jc (KWPairPrincipal314.principal j z) := by
  rw [KWPairPrincipal314.principal_real_symbol, KWPairPrincipal314.principal_real_symbol,
    reSlots_tJ, imSlots_tJ, matrixAction_tJ, matrixAction_tJ]
  exact complexify_tJ t _ _

/-- One scalar bound for the rate from the two operator-norm bounds. -/
theorem rate_bound (c s : ℝ) (dc ds : (Fin 3 → ℝ) →L[ℝ] ℝ) (L : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hdc : ‖dc‖ ≤ L) (hds : ‖ds‖ ≤ L) (j : Fin 3) :
    |c * ds (Pi.single j 1) - s * dc (Pi.single j 1)| ≤ 2 * L := by
  have he : ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  have h1 : |ds (Pi.single j 1)| ≤ L := by
    have h := ds.le_opNorm (Pi.single j 1)
    rw [he, mul_one, Real.norm_eq_abs] at h
    exact h.trans hds
  have h2 : |dc (Pi.single j 1)| ≤ L := by
    have h := dc.le_opNorm (Pi.single j 1)
    rw [he, mul_one, Real.norm_eq_abs] at h
    exact h.trans hdc
  have hc : |c| ≤ 1 := (sq_le_one_iff_abs_le_one c).mp (by nlinarith [sq_nonneg s])
  have hs : |s| ≤ 1 := (sq_le_one_iff_abs_le_one s).mp (by nlinarith [sq_nonneg c])
  have hA : |c * ds (Pi.single j 1)| ≤ L := by
    rw [abs_mul]
    simpa using mul_le_mul hc h1 (abs_nonneg _) zero_le_one
  have hB : |s * dc (Pi.single j 1)| ≤ L := by
    rw [abs_mul]
    simpa using mul_le_mul hs h2 (abs_nonneg _) zero_le_one
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem ordinary_phase_differential (d : KWTargetApproximation.Data) :
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let R : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let J : CValue → CValue := fun z rk =>
    if rk.2 = 0 then 0
    else if rk.2 = 1 then -z (rk.1, 2)
    else z (rk.1, 1)
  let rate : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x j =>
    c x * fderiv ℝ s x (Pi.single j 1) -
      s x * fderiv ℝ c x (Pi.single j 1)
  let X : (Fin 3 → ℝ) → Fin 3 → CValue → CValue := fun x j z =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
      (fderiv ℝ (fun p : Fin 3 → ℝ => R p z) x (Pi.single j 1))
  (∀ x : Fin 3 → ℝ, 0 < B x →
    (∀ (j : Fin 3) (z : CValue), X x j z = (rate x j : ℂ) • J z) ∧
    (∀ z : CValue, X x 2 z = 0) ∧
    (∀ (j : Fin 3) (z w : CValue),
      ⟪X x j z, w⟫_ℂ = -⟪z, X x j w⟫_ℂ) ∧
    (∀ (j : Fin 3) (z : CValue),
      KWPairPrincipal314.principal j (X x j z) =
        X x j (KWPairPrincipal314.principal j z)) ∧
    (∀ (j : Fin 3) (z w : CValue),
      ⟪KWPairPrincipal314.principal j (X x j z), w⟫_ℂ =
        ⟪z, KWPairPrincipal314.principal j (X x j w)⟫_ℂ)) ∧
  (∀ K : Set (Fin 3 → ℝ), IsCompact K →
    (∀ x ∈ K, 0 < B x) →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ (j : Fin 3) (z : CValue),
      ‖X x j z‖ ≤ L * ‖z‖) := by
  intro B c s R J rate X
  have hreg : (∀ x : Fin 3 → ℝ, 0 < B x →
      ContDiffAt ℝ 2 c x ∧ ContDiffAt ℝ 2 s x ∧
      c x ^ 2 + s x ^ 2 = 1 ∧
      (∀ v : Fin 3 → ℝ,
        c x * (fderiv ℝ c x v) + s x * (fderiv ℝ s x v) = 0) ∧
      fderiv ℝ c x (Pi.single (2 : Fin 3) 1) = 0 ∧
      fderiv ℝ s x (Pi.single (2 : Fin 3) 1) = 0) ∧
    (∀ K : Set (Fin 3 → ℝ), IsCompact K →
      (∀ x ∈ K, 0 < B x) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K,
        ‖fderiv ℝ c x‖ ≤ L ∧ ‖fderiv ℝ s x‖ ≤ L) :=
    Input2OrdinaryPhaseRegularity142.ordinary_phase_regularity d
  obtain ⟨hpt, hcpt⟩ := hreg
  have hform : ∀ x : Fin 3 → ℝ, 0 < B x → ∀ (j : Fin 3) (z : CValue),
      X x j z = (rate x j : ℂ) • J z := by
    intro x hx j z
    obtain ⟨hc2, hs2, -, htan, -, -⟩ := hpt x hx
    have hcd : DifferentiableAt ℝ c x := hc2.differentiableAt (by norm_num)
    have hsd : DifferentiableAt ℝ s x := hs2.differentiableAt (by norm_num)
    show Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
        (fderiv ℝ (fun p : Fin 3 → ℝ => Input2OrdinaryPhaseAlgebra139.Rc (c p) (s p) z) x
          (Pi.single j 1)) =
      ((c x * fderiv ℝ s x (Pi.single j 1) - s x * fderiv ℝ c x (Pi.single j 1) : ℝ) : ℂ) •
        Jc z
    rw [fderiv_Rc_apply c s x z hcd hsd]
    exact X_formula (c x) (s x) _ _ (htan _) z
  refine ⟨fun x hx => ?_, ?_⟩
  · have hskew : ∀ (j : Fin 3) (z w : CValue), ⟪X x j z, w⟫_ℂ = -⟪z, X x j w⟫_ℂ := by
      intro j z w
      rw [hform x hx j z, hform x hx j w]
      exact smulJ_skew (rate x j) z w
    have hcomm : ∀ (j : Fin 3) (z : CValue),
        KWPairPrincipal314.principal j (X x j z) = X x j (KWPairPrincipal314.principal j z) := by
      intro j z
      rw [hform x hx j z, hform x hx j (KWPairPrincipal314.principal j z)]
      exact principal_tJ j (rate x j) z
    refine ⟨hform x hx, fun z => ?_, hskew, hcomm, fun j z w => ?_⟩
    · obtain ⟨-, -, -, -, hc0, hs0⟩ := hpt x hx
      rw [hform x hx 2 z]
      have h0 : rate x 2 = 0 := by
        show c x * fderiv ℝ s x (Pi.single (2 : Fin 3) 1) -
          s x * fderiv ℝ c x (Pi.single (2 : Fin 3) 1) = 0
        rw [hc0, hs0]
        ring
      rw [h0]
      simp
    · rw [KWPairPrincipal314.principal_skew, hskew, neg_neg, hcomm]
  · intro K hK hKB
    obtain ⟨L, hL0, hL⟩ := hcpt K hK hKB
    refine ⟨2 * L, by linarith, fun x hx j z => ?_⟩
    obtain ⟨-, -, hcs, -, -, -⟩ := hpt x (hKB x hx)
    obtain ⟨hcL, hsL⟩ := hL x hx
    rw [hform x (hKB x hx) j z]
    exact (norm_smulJ_le (rate x j) z).trans
      (mul_le_mul_of_nonneg_right
        (rate_bound (c x) (s x) (fderiv ℝ c x) (fderiv ℝ s x) L hcs hcL hsL j) (norm_nonneg z))
end Input2OrdinaryPhaseDifferential142
