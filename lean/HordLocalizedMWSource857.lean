import HordRouteAPostU4a814
import HordSmoothLiftClosure852

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Classical Topology ENNReal ContDiff

namespace HordLocalizedMWSource857

/-!
# HordLocalizedMWSource857 (`ORDINARY-HORD-ROUTEA-U5A-LOCALIZED-SOURCE-HYPOTHESES-857-Lean`)

Lean 4.19.0 formalization of Route A unit `U5a` (`HordRouteAPostU4a814.U5aTarget`) and its
`InteriorRegularity4`-conditional corollary `source_hypotheses_of_interiorRegularity`, following
accepted Written 463 (`R463-a`, `work/parallel-kw/ordinary-hmu-cutreg-463/PROOF.md:62-97`),
accepted Written 456 (`R456-a`, `work/parallel-kw/ordinary-hmu-mw53-hyps-456/PROOF.md:57-88`),
accepted 807 (`HordU4aAllSlabKernelIdentity807.lcoord444_lift_eq_zero`),
accepted 814 (`HordRouteAPostU4a814.U5aTarget`), and
accepted 852 (`HordSmoothLiftClosure852.u4Telescope`).
-/

/-- Normal coordinate projection `p ↦ p 3` as a continuous linear map on `Point`. -/
noncomputable def proj3 : KWTargetPerturbation.Point →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (3 : Fin 4)

/-! ## §1. Cutoff `chi463` Calculus (`cutoff-vanishing` and Support Bounds) -/

/-- `chi463 y = 1` for `y ≤ 2` (`2 * y - 4 ≤ 0`). -/
theorem chi463_eq_one_of_le {y : ℝ} (hy : y ≤ 2) :
    HordRouteAPostU4a814.chi463 y = 1 := by
  unfold HordRouteAPostU4a814.chi463
  have h0 : 2 * y - 4 ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos h0, sub_zero]

/-- `chi463 y = 0` for `5 / 2 ≤ y` (`1 ≤ 2 * y - 4`). -/
theorem chi463_eq_zero_of_ge {y : ℝ} (hy : 5 / 2 ≤ y) :
    HordRouteAPostU4a814.chi463 y = 0 := by
  unfold HordRouteAPostU4a814.chi463
  have h1 : (1 : ℝ) ≤ 2 * y - 4 := by linarith
  rw [Real.smoothTransition.one_of_one_le h1, sub_self]

/-- Evaluation of `chi463` at the lower transition endpoint `y = 2`. -/
theorem chi463_two : HordRouteAPostU4a814.chi463 2 = 1 :=
  chi463_eq_one_of_le le_rfl

/-- Evaluation of `chi463` at the upper transition endpoint `y = 5 / 2`. -/
theorem chi463_five_halves : HordRouteAPostU4a814.chi463 (5 / 2) = 0 :=
  chi463_eq_zero_of_ge le_rfl

/-- Nonnegativity of `chi463`. -/
theorem chi463_nonneg (y : ℝ) : 0 ≤ HordRouteAPostU4a814.chi463 y := by
  unfold HordRouteAPostU4a814.chi463
  linarith [Real.smoothTransition.le_one (2 * y - 4)]

/-- Upper bound `chi463 y ≤ 1`. -/
theorem chi463_le_one (y : ℝ) : HordRouteAPostU4a814.chi463 y ≤ 1 := by
  unfold HordRouteAPostU4a814.chi463
  linarith [Real.smoothTransition.nonneg (2 * y - 4)]

/-- Uniform bound `|chi463 y| ≤ 1`. -/
theorem abs_chi463_le_one (y : ℝ) : |HordRouteAPostU4a814.chi463 y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [chi463_nonneg y], chi463_le_one y⟩

/-- Smoothness of `chi463` on `ℝ`. -/
theorem contDiff_chi463 :
    ContDiff ℝ (∞ : WithTop ℕ∞) HordRouteAPostU4a814.chi463 := by
  unfold HordRouteAPostU4a814.chi463
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Differentiability of `chi463` on `ℝ`. -/
theorem differentiable_chi463 : Differentiable ℝ HordRouteAPostU4a814.chi463 :=
  contDiff_chi463.differentiable (by simp)

/-- Continuity of `deriv chi463` on `ℝ`. -/
theorem continuous_deriv_chi463 : Continuous (deriv HordRouteAPostU4a814.chi463) :=
  contDiff_chi463.continuous_deriv (by simp)

/-- `deriv chi463 y = 0` on the open half-line `y < 2`. -/
theorem deriv_chi463_eq_zero_of_lt {y : ℝ} (hy : y < 2) :
    deriv HordRouteAPostU4a814.chi463 y = 0 := by
  have hev : HordRouteAPostU4a814.chi463 =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hy) fun z hz => chi463_eq_one_of_le (le_of_lt hz)
  rw [hev.deriv_eq, deriv_const]

/-- `deriv chi463 y = 0` on the closed half-line `y ≤ 2` (by continuity of `deriv chi463`). -/
theorem deriv_chi463_eq_zero_of_le {y : ℝ} (hy : y ≤ 2) :
    deriv HordRouteAPostU4a814.chi463 y = 0 := by
  have hcl : IsClosed {z : ℝ | deriv HordRouteAPostU4a814.chi463 z = 0} :=
    isClosed_eq continuous_deriv_chi463 continuous_const
  have hsub : Iio (2 : ℝ) ⊆ {z : ℝ | deriv HordRouteAPostU4a814.chi463 z = 0} :=
    fun z hz => deriv_chi463_eq_zero_of_lt hz
  have hcl_sub := hcl.closure_subset_iff.mpr hsub
  rw [closure_Iio] at hcl_sub
  exact hcl_sub hy

/-- `deriv chi463 y = 0` on the open half-line `5 / 2 < y`. -/
theorem deriv_chi463_eq_zero_of_gt {y : ℝ} (hy : 5 / 2 < y) :
    deriv HordRouteAPostU4a814.chi463 y = 0 := by
  have hev : HordRouteAPostU4a814.chi463 =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun z hz => chi463_eq_zero_of_ge (le_of_lt hz)
  rw [hev.deriv_eq, deriv_const]

/-- `deriv chi463 y = 0` on the closed half-line `5 / 2 ≤ y` (by continuity of `deriv chi463`). -/
theorem deriv_chi463_eq_zero_of_ge {y : ℝ} (hy : 5 / 2 ≤ y) :
    deriv HordRouteAPostU4a814.chi463 y = 0 := by
  have hcl : IsClosed {z : ℝ | deriv HordRouteAPostU4a814.chi463 z = 0} :=
    isClosed_eq continuous_deriv_chi463 continuous_const
  have hsub : Ioi (5 / 2 : ℝ) ⊆ {z : ℝ | deriv HordRouteAPostU4a814.chi463 z = 0} :=
    fun z hz => deriv_chi463_eq_zero_of_gt hz
  have hcl_sub := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioi] at hcl_sub
  exact hcl_sub hy

/-- Squared norm contraction under scalar multiplication by `chi463 y`. -/
theorem norm_chi463_smul_sq_le (y : ℝ) (v : KWA1BackgroundInteraction.State) :
    ‖HordRouteAPostU4a814.chi463 y • v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hle : ‖HordRouteAPostU4a814.chi463 y • v‖ ≤ 1 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_chi463_le_one y) (norm_nonneg v)
  rw [one_mul] at hle
  nlinarith [mul_self_le_mul_self (norm_nonneg _) hle]

/-! ## §2. Product / Commutator Formula for `Lcoord785` and Vanishing on `p 3 < 2` -/

/-- Exact Fréchet derivative of `q ↦ chi463 (q 3) • F q` at a point `p` where `F` is differentiable. -/
theorem fderiv_chi463_smul_apply
    {F : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State}
    {p : KWTargetPerturbation.Point} (hF : DifferentiableAt ℝ F p)
    (v : KWTargetPerturbation.Point) :
    fderiv ℝ (fun q => HordRouteAPostU4a814.chi463 (q 3) • F q) p v =
      HordRouteAPostU4a814.chi463 (p 3) • fderiv ℝ F p v +
        (v 3 * deriv HordRouteAPostU4a814.chi463 (p 3)) • F p := by
  have hc : HasFDerivAt (HordRouteAPostU4a814.chi463 ∘ proj3)
      (deriv HordRouteAPostU4a814.chi463 (p 3) • proj3) p :=
    HasDerivAt.comp_hasFDerivAt p (differentiable_chi463 (p 3)).hasDerivAt proj3.hasFDerivAt
  have hsmul := congrArg (fun L => L v) (hc.smul hF.hasFDerivAt).fderiv
  simpa [Function.comp_def, proj3, mul_comm] using hsmul

/-- Exact product/commutator formula for `Lcoord785 M B1` on `q ↦ chi463 (q 3) • F q`:
`Lcoord785 M B1 (chi463 (· 3) • F) p = chi463 (p 3) • Lcoord785 M B1 F p + deriv chi463 (p 3) • M 3 (F p)`. -/
theorem lcoord785_chi463_smul
    (M : Fin 4 → KWA1BackgroundInteraction.State →L[ℝ] KWA1BackgroundInteraction.State)
    (B1 : KWA1BackgroundInteraction.State →L[ℝ] KWA1BackgroundInteraction.State)
    {F : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State}
    {p : KWTargetPerturbation.Point} (hF : DifferentiableAt ℝ F p) :
    HordR444CoordinateOperator785.Lcoord785 M B1
      (fun q => HordRouteAPostU4a814.chi463 (q 3) • F q) p =
    HordRouteAPostU4a814.chi463 (p 3) • HordR444CoordinateOperator785.Lcoord785 M B1 F p +
      deriv HordRouteAPostU4a814.chi463 (p 3) • M 3 (F p) := by
  unfold HordR444CoordinateOperator785.Lcoord785
  have hsum :
      (∑ j : Fin 4,
        M j (fderiv ℝ (fun q => HordRouteAPostU4a814.chi463 (q 3) • F q) p (Pi.single j 1))) =
      HordRouteAPostU4a814.chi463 (p 3) • (∑ j : Fin 4, M j (fderiv ℝ F p (Pi.single j 1))) +
        deriv HordRouteAPostU4a814.chi463 (p 3) • M 3 (F p) := by
    calc (∑ j : Fin 4,
            M j (fderiv ℝ (fun q => HordRouteAPostU4a814.chi463 (q 3) • F q) p (Pi.single j 1)))
      _ = ∑ j : Fin 4,
            (HordRouteAPostU4a814.chi463 (p 3) • M j (fderiv ℝ F p (Pi.single j 1)) +
              (((Pi.single j (1 : ℝ) : KWTargetPerturbation.Point) 3) *
                deriv HordRouteAPostU4a814.chi463 (p 3)) • M j (F p)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [fderiv_chi463_smul_apply hF, map_add, map_smul, map_smul]
      _ = (∑ j : Fin 4, HordRouteAPostU4a814.chi463 (p 3) • M j (fderiv ℝ F p (Pi.single j 1))) +
            ∑ j : Fin 4,
              (((Pi.single j (1 : ℝ) : KWTargetPerturbation.Point) 3) *
                deriv HordRouteAPostU4a814.chi463 (p 3)) • M j (F p) :=
          Finset.sum_add_distrib
      _ = HordRouteAPostU4a814.chi463 (p 3) • (∑ j : Fin 4, M j (fderiv ℝ F p (Pi.single j 1))) +
            deriv HordRouteAPostU4a814.chi463 (p 3) • M 3 (F p) := by
          rw [← Finset.smul_sum]
          congr 1
          rw [Finset.sum_eq_single (3 : Fin 4)]
          · simp
          · intro j _ hj
            have h0 : (Pi.single j (1 : ℝ) : KWTargetPerturbation.Point) 3 = 0 := by
              simp [Pi.single_apply, hj, Ne.symm hj]
            rw [h0, zero_mul, zero_smul]
          · intro h3
            exact False.elim (h3 (Finset.mem_univ _))
  have hB1 :
      (p 3)⁻¹ • B1 (HordRouteAPostU4a814.chi463 (p 3) • F p) =
        HordRouteAPostU4a814.chi463 (p 3) • ((p 3)⁻¹ • B1 (F p)) := by
    rw [map_smul, smul_comm]
  rw [hsum, hB1, smul_add]
  abel

/-- On all of `KWMW272.Slab`, for `u ∈ KsetS1 k (PhysLm0 k) lam`, the accepted 807 kernel identity
`lcoord444_lift_eq_zero` kills the bulk `chi463 • Lcoord785 (lift k u)` term, reducing
`Lcoord785 M444 B1444 Ψ p` to the pure cutoff-derivative commutator
`deriv chi463 (p 3) • M444 3 (lift k u p)`. -/
theorem lcoord444_cutoff_lift_eq
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW272.Slab) :
    HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
      HordR444CoordinateOperator785.B1444
      (fun q => HordRouteAPostU4a814.chi463 (q 3) • KWMW272.lift k u q) p =
    deriv HordRouteAPostU4a814.chi463 (p 3) •
      HordR444CoordinateOperator785.M444 3 (KWMW272.lift k u p) := by
  have hdiff : DifferentiableAt ℝ (KWMW272.lift k u) p :=
    (hu.1.1 p hp).differentiableAt (KWMW272.Slab_open.mem_nhds hp)
  rw [lcoord785_chi463_smul _ _ hdiff,
    HordU4aAllSlabKernelIdentity807.lcoord444_lift_eq_zero k lam u hu p hp,
    smul_zero, zero_add]

/-- Below `p 3 ≤ 2` on `KWMW272.Slab`, `Lcoord785 M444 B1444 Ψ p = 0`. -/
theorem lcoord444_cutoff_lift_eq_zero_of_le
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW272.Slab) (hp3 : p 3 ≤ 2) :
    HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
      HordR444CoordinateOperator785.B1444
      (fun q => HordRouteAPostU4a814.chi463 (q 3) • KWMW272.lift k u q) p = 0 := by
  rw [lcoord444_cutoff_lift_eq k lam u hu hp, deriv_chi463_eq_zero_of_le hp3, zero_smul]

/-- Above `5 / 2 ≤ p 3` on `KWMW272.Slab`, `Lcoord785 M444 B1444 Ψ p = 0`. -/
theorem lcoord444_cutoff_lift_eq_zero_of_ge
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW272.Slab) (hp3 : 5 / 2 ≤ p 3) :
    HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
      HordR444CoordinateOperator785.B1444
      (fun q => HordRouteAPostU4a814.chi463 (q 3) • KWMW272.lift k u q) p = 0 := by
  rw [lcoord444_cutoff_lift_eq k lam u hu hp, deriv_chi463_eq_zero_of_ge hp3, zero_smul]

/-! ## §3. Value Weighted `L²` Bound (`value-weighted-l2`, Conjunct 2) -/

/-- For all `y : ℝ`, the one-sided weight radius satisfies `rS1 y ≤ y`. -/
theorem rS1_le_self (y : ℝ) : KWOneSided419.rS1 y ≤ y := by
  rcases le_or_gt y 1 with hle1 | hgt1
  · rw [KWOneSided419.rS1_lo hle1]
  · unfold KWOneSided419.rS1
    have hs0 : 0 ≤ Real.smoothTransition (y - 1) := Real.smoothTransition.nonneg (y - 1)
    nlinarith

/-- On `0 < y ≤ 5 / 2`, `y ≤ (5 / 2) * rS1 y`. -/
theorem self_le_five_halves_mul_rS1 {y : ℝ} (hy0 : 0 < y) (hy52 : y ≤ 5 / 2) :
    y ≤ (5 / 2 : ℝ) * KWOneSided419.rS1 y := by
  rcases le_or_gt y 1 with hle1 | hgt1
  · rw [KWOneSided419.rS1_lo hle1]
    linarith
  · have hr1 : 1 ≤ KWOneSided419.rS1 y := KWOneSided419.rS1_ge_one hgt1.le
    linarith

/-- Positive comparison factor `max 1 ((5 / 2) ^ (-2 * lam - 1))` bounding `y ^ (-2 * lam - 1)`
by `rS1 y ^ (-2 * lam - 1)` on `(0, 5 / 2]` for every real weight `lam`. -/
noncomputable def valueWeightConst (lam : ℝ) : ℝ :=
  max 1 ((5 / 2 : ℝ) ^ (-2 * lam - 1))

theorem valueWeightConst_pos (lam : ℝ) : 0 < valueWeightConst lam :=
  lt_max_of_lt_left zero_lt_one

/-- For all `lam : ℝ` and `y ∈ (0, 5 / 2]`,
`y ^ (-2 * lam - 1) ≤ valueWeightConst lam * rS1 y ^ (-2 * lam - 1)` regardless of the sign
of `-2 * lam - 1`. -/
theorem rpow_le_valueWeightConst_mul_rS1_rpow (lam : ℝ) {y : ℝ}
    (hy0 : 0 < y) (hy52 : y ≤ 5 / 2) :
    y ^ (-2 * lam - 1) ≤
      valueWeightConst lam * KWOneSided419.rS1 y ^ (-2 * lam - 1) := by
  have hrpos : 0 < KWOneSided419.rS1 y := KWOneSided419.rS1_pos hy0
  unfold valueWeightConst
  rcases le_or_gt 0 (-2 * lam - 1) with hexp | hexp
  · have h1 : y ^ (-2 * lam - 1) ≤
        ((5 / 2 : ℝ) * KWOneSided419.rS1 y) ^ (-2 * lam - 1) :=
      Real.rpow_le_rpow hy0.le (self_le_five_halves_mul_rS1 hy0 hy52) hexp
    rw [Real.mul_rpow (by norm_num) hrpos.le] at h1
    have hmax : (5 / 2 : ℝ) ^ (-2 * lam - 1) ≤ max 1 ((5 / 2 : ℝ) ^ (-2 * lam - 1)) :=
      le_max_right _ _
    exact h1.trans (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hrpos.le _))
  · have h1 : y ^ (-2 * lam - 1) ≤ KWOneSided419.rS1 y ^ (-2 * lam - 1) :=
      Real.rpow_le_rpow_of_nonpos hrpos (rS1_le_self y) hexp.le
    have hmax : (1 : ℝ) ≤ max 1 ((5 / 2 : ℝ) ^ (-2 * lam - 1)) := le_max_left _ _
    calc y ^ (-2 * lam - 1)
      _ ≤ 1 * KWOneSided419.rS1 y ^ (-2 * lam - 1) := by linarith
      _ ≤ max 1 ((5 / 2 : ℝ) ^ (-2 * lam - 1)) * KWOneSided419.rS1 y ^ (-2 * lam - 1) :=
          mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hrpos.le _)

/-- Pointwise domination of the `WeightedL2 lam` integrand of `Ψ` on `Q0box k` by
`valueWeightConst lam * weightedDensityW rS1 lam (T268 k u) p`. -/
theorem cutoff_lift_weighted_value_le_weightedDensityW
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW268.Q0box k) :
    (p 3) ^ (-2 * lam - 1) *
        ‖HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p‖ ^ 2 ≤
      valueWeightConst lam *
        KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
  rcases le_or_gt (p 3) (5 / 2) with hle | hgt
  · have hw := rpow_le_valueWeightConst_mul_rS1_rpow lam hp.2.1 hle
    have hT : KWMW272.lift k u p = KWMW268.T268 k u p :=
      (HordCompactLocalIntegrability843.T268_eq_lift_on_Q0box k u hp).symm
    have hnorm :
        ‖HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p‖ ^ 2 ≤
          KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p := by
      have h1 : ‖HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p‖ ^ 2 ≤
          ‖KWMW268.T268 k u p‖ ^ 2 := by
        rw [← hT]
        exact norm_chi463_smul_sq_le (p 3) (KWMW272.lift k u p)
      exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hwpos : 0 ≤ (p 3) ^ (-2 * lam - 1) := Real.rpow_nonneg hp.2.1.le _
    calc (p 3) ^ (-2 * lam - 1) *
            ‖HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p‖ ^ 2
      _ ≤ (p 3) ^ (-2 * lam - 1) *
            KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
          mul_le_mul_of_nonneg_left hnorm hwpos
      _ ≤ (valueWeightConst lam * KWOneSided419.rS1 (p 3) ^ (-2 * lam - 1)) *
            KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
          mul_le_mul_of_nonneg_right hw (HordCompactLocalIntegrability843.scaledJetW_rS1_nonneg k u p)
      _ = valueWeightConst lam *
            KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
          unfold KWOneSided419.weightedDensityW
          ring
  · rw [chi463_eq_zero_of_ge hgt.le, zero_smul, norm_zero, sq, mul_zero, mul_zero]
    exact mul_nonneg (valueWeightConst_pos lam).le
      (HordCompactLocalIntegrability843.weightedDensityW_rS1_nonneg k lam u hp)

/-- Obligation `value-weighted-l2` (Conjunct 2 of `U5aTarget`):
`WeightedL2 lam (Q0box k) (fun p => chi463 (p 3) • lift k u p)` for `u ∈ XlamS1 k lam`. -/
theorem weightedL2_cutoff_lift
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.XlamS1 k lam) :
    HordRouteAPostU4a814.WeightedL2 lam (KWMW268.Q0box k)
      (fun p => HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p) := by
  unfold HordRouteAPostU4a814.WeightedL2
  have hC : 0 ≤ valueWeightConst lam := (valueWeightConst_pos lam).le
  have hle :
      ∫⁻ p in KWMW268.Q0box k,
        ENNReal.ofReal
          ((p 3) ^ (-2 * lam - 1) *
            ‖HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (valueWeightConst lam) *
        ∫⁻ p in KWMW268.Q0box k,
          ENNReal.ofReal
            (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p) ∂volume := by
    calc ∫⁻ p in KWMW268.Q0box k,
            ENNReal.ofReal
              ((p 3) ^ (-2 * lam - 1) *
                ‖HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p‖ ^ 2) ∂volume
      _ ≤ ∫⁻ p in KWMW268.Q0box k,
            ENNReal.ofReal (valueWeightConst lam) *
              ENNReal.ofReal
                (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p)
              ∂volume := by
          refine setLIntegral_mono' (KWL0321.Q0box_open k).measurableSet fun p hp => ?_
          rw [← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (cutoff_lift_weighted_value_le_weightedDensityW k lam u hp)
      _ = ENNReal.ofReal (valueWeightConst lam) *
            ∫⁻ p in KWMW268.Q0box k,
              ENNReal.ofReal
                (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p)
              ∂volume :=
          lintegral_const_mul' (ENNReal.ofReal (valueWeightConst lam)) _ ENNReal.ofReal_ne_top
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2.2)

/-! ## §4. Source Weighted `L²` Bound (`source-weighted-l2`, Conjunct 3) -/

/-- Lower corner of the compact transition box `[-a_k, a_k]^3 × [2, 5/2]`. -/
noncomputable def boxLo (k : ℕ) : KWTargetPerturbation.Point :=
  fun i => if (i : ℕ) < 3 then -KWMW268.a k else 2

/-- Upper corner of the compact transition box `[-a_k, a_k]^3 × [2, 5/2]`. -/
noncomputable def boxHi (k : ℕ) : KWTargetPerturbation.Point :=
  fun i => if (i : ℕ) < 3 then KWMW268.a k else 5 / 2

/-- Compact transition box `Kbox k = [-a_k, a_k]^3 × [2, 5/2] ⊂ Slab`. -/
noncomputable def Kbox (k : ℕ) : Set KWTargetPerturbation.Point :=
  Icc (boxLo k) (boxHi k)

theorem Kbox_subset_Slab (k : ℕ) : Kbox k ⊆ KWMW272.Slab := by
  intro p hp
  have hlo : (2 : ℝ) ≤ p 3 := by
    have h := hp.1 3
    simp only [boxLo, show ¬ ((3 : Fin 4) : ℕ) < 3 by decide, ↓reduceIte] at h
    exact h
  have hhi : p 3 ≤ 5 / 2 := by
    have h := hp.2 3
    simp only [boxHi, show ¬ ((3 : Fin 4) : ℕ) < 3 by decide, ↓reduceIte] at h
    exact h
  exact ⟨by linarith, by linarith⟩

theorem mem_Kbox_of_mem_Q0box {k : ℕ} {p : KWTargetPerturbation.Point}
    (hp : p ∈ KWMW268.Q0box k) (h2 : 2 ≤ p 3) (h52 : p 3 ≤ 5 / 2) :
    p ∈ Kbox k := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold boxLo
    split_ifs with hi
    · exact (hp.1 ⟨i, hi⟩).1.le
    · have hi3 : i = 3 := Fin.ext (by omega)
      subst hi3
      exact h2
  · unfold boxHi
    split_ifs with hi
    · exact (hp.1 ⟨i, hi⟩).2.le
    · have hi3 : i = 3 := Fin.ext (by omega)
      subst hi3
      exact h52

/-- Weighted squared-norm density of the localized commutator source on `Slab`. -/
noncomputable def sourceDensity (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (p : KWTargetPerturbation.Point) : ℝ :=
  (p 3) ^ (-2 * (lam - 1) - 1) *
    ‖deriv HordRouteAPostU4a814.chi463 (p 3) •
      HordR444CoordinateOperator785.M444 3 (KWMW272.lift k u p)‖ ^ 2

/-- Continuity of `sourceDensity k lam u` on the compact transition box `Kbox k ⊂ Slab`. -/
theorem continuousOn_sourceDensity
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hcont : ContinuousOn (KWMW272.lift k u) KWMW272.Slab) :
    ContinuousOn (sourceDensity k lam u) (Kbox k) := by
  have h3 : ContinuousOn (fun p : KWTargetPerturbation.Point => p 3) (Kbox k) :=
    proj3.continuous.continuousOn
  have hne : ∀ p ∈ Kbox k, p 3 ≠ 0 ∨ 0 ≤ -2 * (lam - 1) - 1 := by
    intro p hp
    left
    have hlo : (2 : ℝ) ≤ p 3 := by
      have h := hp.1 3
      simp only [boxLo, show ¬ ((3 : Fin 4) : ℕ) < 3 by decide, ↓reduceIte] at h
      exact h
    linarith
  have hrpow : ContinuousOn
      (fun p : KWTargetPerturbation.Point => (p 3) ^ (-2 * (lam - 1) - 1)) (Kbox k) :=
    h3.rpow_const hne
  have hderiv : ContinuousOn
      (fun p : KWTargetPerturbation.Point => deriv HordRouteAPostU4a814.chi463 (p 3)) (Kbox k) :=
    (continuous_deriv_chi463.comp proj3.continuous).continuousOn
  have hM : ContinuousOn
      (fun p : KWTargetPerturbation.Point =>
        HordR444CoordinateOperator785.M444 3 (KWMW272.lift k u p)) (Kbox k) :=
    (HordR444CoordinateOperator785.M444 3).continuous.comp_continuousOn
      (hcont.mono (Kbox_subset_Slab k))
  exact hrpow.mul (((hderiv.smul hM).norm).pow 2)

/-- Outside `Kbox k`, the localized source density vanishes identically at every point of `Q0box k`. -/
theorem sourceDensity_eq_zero_of_mem_Q0box_of_not_mem_Kbox
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW268.Q0box k) (hpK : p ∉ Kbox k) :
    sourceDensity k lam u p = 0 := by
  unfold sourceDensity
  have hout : p 3 < 2 ∨ 5 / 2 < p 3 := by
    by_contra h
    push_neg at h
    exact hpK (mem_Kbox_of_mem_Q0box hp h.1 h.2)
  rcases hout with hlt | hgt
  · rw [deriv_chi463_eq_zero_of_le hlt.le, zero_smul, norm_zero, sq, mul_zero, mul_zero]
  · rw [deriv_chi463_eq_zero_of_ge hgt.le, zero_smul, norm_zero, sq, mul_zero, mul_zero]

/-- Obligation `source-weighted-l2` (Conjunct 3 of `U5aTarget`):
`WeightedL2 (lam - 1) (Q0box k) (Lcoord785 M444 B1444 Ψ)` holds for every
`u ∈ KsetS1 k (PhysLm0 k) lam`. -/
theorem weightedL2_lcoord444_cutoff_lift
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (hcont : ContinuousOn (KWMW272.lift k u) KWMW272.Slab) :
    HordRouteAPostU4a814.WeightedL2 (lam - 1) (KWMW268.Q0box k)
      (HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
        HordR444CoordinateOperator785.B1444
        (fun p => HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p)) := by
  unfold HordRouteAPostU4a814.WeightedL2
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_sourceDensity k lam u hcont)
  let B : ℝ≥0∞ := ENNReal.ofReal (max C 0)
  have hle :
      ∫⁻ p in KWMW268.Q0box k,
        ENNReal.ofReal
          ((p 3) ^ (-2 * (lam - 1) - 1) *
            ‖HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
              HordR444CoordinateOperator785.B1444
              (fun q => HordRouteAPostU4a814.chi463 (q 3) • KWMW272.lift k u q) p‖ ^ 2)
          ∂volume ≤
      B * volume (Kbox k) := by
    calc ∫⁻ p in KWMW268.Q0box k,
            ENNReal.ofReal
              ((p 3) ^ (-2 * (lam - 1) - 1) *
                ‖HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
                  HordR444CoordinateOperator785.B1444
                  (fun q => HordRouteAPostU4a814.chi463 (q 3) • KWMW272.lift k u q) p‖ ^ 2)
              ∂volume
      _ ≤ ∫⁻ p in KWMW268.Q0box k, (Kbox k).indicator (fun _ => B) p ∂volume := by
          refine setLIntegral_mono' (KWL0321.Q0box_open k).measurableSet fun p hp => ?_
          rw [lcoord444_cutoff_lift_eq k lam u hu hp.2]
          change ENNReal.ofReal (sourceDensity k lam u p) ≤ (Kbox k).indicator (fun _ => B) p
          by_cases hpK : p ∈ Kbox k
          · rw [Set.indicator_of_mem hpK]
            refine ENNReal.ofReal_le_ofReal ?_
            exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC p hpK).trans (le_max_left C 0))
          · rw [Set.indicator_of_not_mem hpK,
              sourceDensity_eq_zero_of_mem_Q0box_of_not_mem_Kbox k lam u hp hpK,
              ENNReal.ofReal_zero]
      _ ≤ ∫⁻ p, (Kbox k).indicator (fun _ => B) p ∂volume :=
          setLIntegral_le_lintegral (KWMW268.Q0box k) _
      _ = ∫⁻ _ in Kbox k, B ∂volume :=
          lintegral_indicator measurableSet_Icc (fun _ => B)
      _ = B * volume (Kbox k) :=
          setLIntegral_const (Kbox k) B
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top)

/-! ## §5. Target Theorems (`SKELETON.lean`) -/

theorem source_hypotheses : HordRouteAPostU4a814.U5aTarget := by
  intro hU4 k lam hlam u hu
  have hlift : ContDiffOn ℝ (∞ : WithTop ℕ∞) (KWMW272.lift k u) KWMW272.Slab :=
    hU4 k lam hlam.2 u hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_chi463.comp proj3.contDiff).contDiffOn.smul hlift)
  · exact weightedL2_cutoff_lift k lam u hu.1
  · exact weightedL2_lcoord444_cutoff_lift k lam u hu hlift.continuousOn
  · intro p hp hp3
    exact lcoord444_cutoff_lift_eq_zero_of_le k lam u hu hp hp3.le
  · intro p _ hp3
    dsimp only
    rw [chi463_eq_one_of_le hp3.le, one_smul]

theorem source_hypotheses_of_interiorRegularity
    (hIR4 : ImpCutRegStatements773.InteriorRegularity4) :
    ∀ (k : ℕ) (lam : ℝ), ImpCutRegStatements773.MWEllipticWeight lam →
      ∀ u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam,
        let Ψ : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State :=
          fun p => HordRouteAPostU4a814.chi463 (p 3) • KWMW272.lift k u p
        ContDiffOn ℝ (∞ : WithTop ℕ∞) Ψ KWMW272.Slab ∧
        HordRouteAPostU4a814.WeightedL2 lam (KWMW268.Q0box k) Ψ ∧
        HordRouteAPostU4a814.WeightedL2 (lam - 1) (KWMW268.Q0box k)
          (HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
            HordR444CoordinateOperator785.B1444 Ψ) ∧
        (∀ p ∈ KWMW272.Slab, p 3 < 2 →
          HordR444CoordinateOperator785.Lcoord785 HordR444CoordinateOperator785.M444
            HordR444CoordinateOperator785.B1444 Ψ p = 0) ∧
        (∀ p ∈ KWMW272.Slab, p 3 < 2 → Ψ p = KWMW272.lift k u p) :=
  source_hypotheses (HordSmoothLiftClosure852.u4Telescope hIR4)

end HordLocalizedMWSource857
