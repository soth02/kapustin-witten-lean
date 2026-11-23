import CRadialInterface
import CHardyControls

/-! # Hilbert-valued Hardy inequality on a radial core interval (Gate B, dispatch 006)

`KWCHalfLineHardy.hardy` gives the **scalar** half-line Hardy inequality.  The
radial reduction of the Kapustin–Witten operator produces a field with values in
the *angular Hilbert space* `E`, not in `ℝ`, so the scalar statement is not the
one the consumer needs and renaming its type would not prove it.

This file proves the genuine `E`-valued statement for an arbitrary real Hilbert
space `E`: the field `V : ℝ → E` is smooth, vanishes at both ends of a positive
interval, and

  `∫ ‖r⁻¹ • V r‖² ≤ 4 ∫ ‖V′ r‖²`.

The proof differentiates `⟪V,V⟫/r` (whose derivative is `2⟪V′,V⟫/r - ‖V/r‖²` by
the inner-product product rule) and closes with the **pointwise** Cauchy–Schwarz
`⟪V′,V⟫ ≤ ‖V′‖‖V‖` followed by the **pointwise** Young inequality.  No integral
Cauchy–Schwarz is used, and no finite basis of `E` is chosen: `E` is never
assumed finite-dimensional or separable.

Constant: the sharp `4`, as in the scalar case.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace KWCRadialHardy

open MeasureTheory Set intervalIntegral
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : ℝ → E}

/-- Strict positivity on the interval, from a positive left endpoint. -/
theorem pos_of_mem {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) : ∀ x ∈ uIcc c d, 0 < x := by
  intro x hx
  rw [uIcc_of_le hcd] at hx
  exact lt_of_lt_of_le hc hx.1

/-- The exact derivative used for integration by parts, valid off the origin.
`d/dr (⟪V,V⟫/r) = 2⟪V′,V⟫/r - (‖V‖/r)²`.  This is the vector-valued replacement
for the scalar quotient rule: the numerator is differentiated with the
inner-product product rule, not with `pow`. -/
theorem hasDerivAt_normSq_div (hd : ∀ x, HasDerivAt V (deriv V x) x) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun x => ⟪V x, V x⟫_ℝ / x)
      (2 * ⟪deriv V R, V R⟫_ℝ / R - (‖V R‖ / R) ^ 2) R := by
  have hnum : HasDerivAt (fun x => ⟪V x, V x⟫_ℝ) (2 * ⟪deriv V R, V R⟫_ℝ) R := by
    have h := (hd R).inner ℝ (hd R)
    convert h using 1
    rw [real_inner_comm (deriv V R) (V R)]
    ring
  have h := hnum.div (hasDerivAt_id R) hR
  convert h using 1
  rw [real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- **Integration by parts, `E`-valued.**  With the field vanishing at both ends
of a positive interval, the Hardy integrand equals the cross term `2⟪V′,V⟫/r`. -/
theorem hardy_ibp (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hVc : V c = 0) (hVd : V d = 0) :
    (∫ R in c..d, (‖V R‖ / R) ^ 2) = ∫ R in c..d, 2 * ⟪deriv V R, V R⟫_ℝ / R := by
  have hd : ∀ x, HasDerivAt V (deriv V x) x := fun x =>
    (hV.differentiable (by simp) x).hasDerivAt
  have hVcont : Continuous V := hV.continuous
  have hdcont : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hne := KWCHalfLineHardy.ne_zero_of_mem hc hcd
  have hA : ContinuousOn (fun R : ℝ => 2 * ⟪deriv V R, V R⟫_ℝ / R) (uIcc c d) :=
    (continuousOn_const.mul (hdcont.inner hVcont).continuousOn).div continuousOn_id hne
  have hB : ContinuousOn (fun R : ℝ => (‖V R‖ / R) ^ 2) (uIcc c d) :=
    ((hVcont.norm.continuousOn).div continuousOn_id hne).pow 2
  have hFTC : (∫ R in c..d, (2 * ⟪deriv V R, V R⟫_ℝ / R - (‖V R‖ / R) ^ 2))
      = ⟪V d, V d⟫_ℝ / d - ⟪V c, V c⟫_ℝ / c :=
    integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_normSq_div hd (hne x hx))
      ((hA.sub hB).intervalIntegrable)
  rw [hVc, hVd] at hFTC
  rw [intervalIntegral.integral_sub hA.intervalIntegrable hB.intervalIntegrable] at hFTC
  simp at hFTC
  linarith

/-- Scalar Young inequality, stated on bare reals so that no division survives
into the arithmetic: `t ≤ b·a → 2t ≤ a²/2 + 2b²`. -/
theorem young_real {t a b : ℝ} (h : t ≤ b * a) : 2 * t ≤ (1/2) * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b), h]

/-- **Pointwise Cauchy–Schwarz + Young.**  The only place where the inner product
meets the norms; there is no integral Cauchy–Schwarz anywhere in this file. -/
theorem young_pointwise (R : ℝ) (hR : 0 < R) (v w : E) :
    2 * ⟪w, v⟫_ℝ / R ≤ (1/2) * (‖v‖ / R) ^ 2 + 2 * ‖w‖ ^ 2 := by
  have hcs : ⟪w, v⟫_ℝ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
  have h1 : ⟪w, v⟫_ℝ / R ≤ (‖w‖ * ‖v‖) / R := by gcongr
  rw [mul_div_assoc] at h1
  calc 2 * ⟪w, v⟫_ℝ / R = 2 * (⟪w, v⟫_ℝ / R) := by ring
    _ ≤ (1/2) * (‖v‖ / R) ^ 2 + 2 * ‖w‖ ^ 2 := young_real h1

/-- **Hardy inequality for a Hilbert-space-valued field, sharp constant 4**
(quotient form). -/
theorem hardy (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hVc : V c = 0) (hVd : V d = 0) :
    (∫ R in c..d, (‖V R‖ / R) ^ 2) ≤ 4 * ∫ R in c..d, ‖deriv V R‖ ^ 2 := by
  have hVcont : Continuous V := hV.continuous
  have hdcont : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hne := KWCHalfLineHardy.ne_zero_of_mem hc hcd
  have hA : ContinuousOn (fun R : ℝ => 2 * ⟪deriv V R, V R⟫_ℝ / R) (uIcc c d) :=
    (continuousOn_const.mul (hdcont.inner hVcont).continuousOn).div continuousOn_id hne
  have hB : ContinuousOn (fun R : ℝ => (‖V R‖ / R) ^ 2) (uIcc c d) :=
    ((hVcont.norm.continuousOn).div continuousOn_id hne).pow 2
  have hD : ContinuousOn (fun R : ℝ => ‖deriv V R‖ ^ 2) (uIcc c d) :=
    (hdcont.norm.continuousOn).pow 2
  have hC : ContinuousOn (fun R : ℝ => (1/2) * (‖V R‖ / R) ^ 2 + 2 * ‖deriv V R‖ ^ 2) (uIcc c d) :=
    (continuousOn_const.mul hB).add (continuousOn_const.mul hD)
  have hpt : ∀ R ∈ uIcc c d,
      2 * ⟪deriv V R, V R⟫_ℝ / R ≤ (1/2) * (‖V R‖ / R) ^ 2 + 2 * ‖deriv V R‖ ^ 2 := by
    intro R hR
    exact young_pointwise R (pos_of_mem hc hcd R hR) (V R) (deriv V R)
  have hmono : (∫ R in c..d, 2 * ⟪deriv V R, V R⟫_ℝ / R)
      ≤ ∫ R in c..d, ((1/2) * (‖V R‖ / R) ^ 2 + 2 * ‖deriv V R‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on hcd hA.intervalIntegrable hC.intervalIntegrable
    intro x hx
    exact hpt x (by rw [uIcc_of_le hcd]; exact hx)
  rw [intervalIntegral.integral_add (continuousOn_const.mul hB).intervalIntegrable
    (continuousOn_const.mul hD).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hIBP := hardy_ibp hV hc hcd hVc hVd
  rw [hIBP] at hmono ⊢
  linarith

/-- **B1 — Hilbert-valued Hardy inequality, scalar-multiplication form.**
For a real Hilbert space `E`, a smooth `V : ℝ → E` vanishing at both ends of
`[c,d]` with `0 < c ≤ d`:  `∫ ‖r⁻¹ • V r‖² ≤ 4 ∫ ‖V′ r‖²`. -/
theorem hardy_smul (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hVc : V c = 0) (hVd : V d = 0) :
    (∫ r in c..d, ‖(r⁻¹ : ℝ) • V r‖ ^ 2) ≤ 4 * ∫ r in c..d, ‖deriv V r‖ ^ 2 := by
  have hcongr : (∫ r in c..d, ‖(r⁻¹ : ℝ) • V r‖ ^ 2) = ∫ r in c..d, (‖V r‖ / r) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 < x := pos_of_mem hc hcd x hx
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hx0]
    rw [div_eq_inv_mul]
  rw [hcongr]
  exact hardy hV hc hcd hVc hVd

/-! ## B2 — positive fixtures: the theorem applies to genuinely nonzero fields

`hardy_smul` is not vacuous.  Two witnesses are exhibited: the scalar profile
`(r-1)(2-r)` read in the Hilbert space `E = ℝ`, and the same profile with values
in an *arbitrary* Hilbert space `E`, whose value at `3/2` is nonzero whenever the
direction vector is.
-/

theorem one_le_two : (1:ℝ) ≤ 2 := by norm_num

/-- The fixture profile, `E = ℝ`. -/
def fixture (R : ℝ) : ℝ := (R - 1) * (2 - R)

theorem fixture_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) fixture :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)

/-- The fixture is genuinely nonzero: `V (3/2) = 1/4`. -/
theorem fixture_nonzero : fixture (3/2) = (1/4 : ℝ) := by norm_num [fixture]

/-- **B2 (a).**  The Hilbert-valued theorem, instantiated at `E = ℝ`, applied to
an actual nonzero field. -/
theorem fixture_hardy :
    (∫ r in (1:ℝ)..2, ‖(r⁻¹ : ℝ) • fixture r‖ ^ 2)
      ≤ 4 * ∫ r in (1:ℝ)..2, ‖deriv fixture r‖ ^ 2 :=
  hardy_smul fixture_smooth one_pos one_le_two (by norm_num [fixture]) (by norm_num [fixture])

/-- The same profile with values in an arbitrary real Hilbert space `E`. -/
def vecFixture (e : E) (R : ℝ) : E := ((R - 1) * (2 - R)) • e

theorem vecFixture_smooth (e : E) : ContDiff ℝ (∞ : WithTop ℕ∞) (vecFixture e) :=
  ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)).smul contDiff_const

theorem vecFixture_value (e : E) : vecFixture e (3/2) = (1/4 : ℝ) • e := by
  norm_num [vecFixture]

/-- Genuinely nonzero in `E`: the field takes a nonzero value at an interior point. -/
theorem vecFixture_ne_zero (e : E) (he : e ≠ 0) : vecFixture e (3/2) ≠ 0 := by
  rw [vecFixture_value]
  exact smul_ne_zero (by norm_num) he

theorem vecFixture_left (e : E) : vecFixture e 1 = 0 := by simp [vecFixture]

theorem vecFixture_right (e : E) : vecFixture e 2 = 0 := by simp [vecFixture]

/-- **B2 (b).**  The `E`-valued theorem applied to an actual `E`-valued field. -/
theorem vecFixture_hardy (e : E) :
    (∫ r in (1:ℝ)..2, ‖(r⁻¹ : ℝ) • vecFixture e r‖ ^ 2)
      ≤ 4 * ∫ r in (1:ℝ)..2, ‖deriv (vecFixture e) r‖ ^ 2 :=
  hardy_smul (vecFixture_smooth e) one_pos one_le_two (vecFixture_left e) (vecFixture_right e)

/-- The bounded quantity is strictly positive, so `B2 (b)` is not a bound on zero. -/
theorem vecFixture_hardy_lhs_pos (e : E) (he : e ≠ 0) :
    0 < ∫ r in (1:ℝ)..2, ‖(r⁻¹ : ℝ) • vecFixture e r‖ ^ 2 := by
  have hne0 : ∀ x ∈ uIcc (1:ℝ) 2, x ≠ 0 := KWCHalfLineHardy.ne_zero_of_mem one_pos one_le_two
  have hcont : ContinuousOn (fun r : ℝ => ‖(r⁻¹ : ℝ) • vecFixture e r‖ ^ 2) (uIcc (1:ℝ) 2) :=
    (((continuousOn_id.inv₀ hne0).smul
      (vecFixture_smooth e).continuous.continuousOn).norm).pow 2
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable ?_ (by norm_num)
  intro x hx
  have hx1 : (1:ℝ) < x := hx.1
  have hx2 : x < 2 := hx.2
  have hx0 : (0:ℝ) < x := by linarith
  have hprof : ((x - 1) * (2 - x)) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (by linarith))
  have hne : (x⁻¹ : ℝ) • vecFixture e x ≠ 0 :=
    smul_ne_zero (inv_ne_zero (ne_of_gt hx0)) (smul_ne_zero hprof he)
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-! ## B2 (c) — an infinite-dimensional witness

`E` is arbitrary, so the theorem is not a finite-dimensional statement in
disguise.  Here it is instantiated at the infinite-dimensional Hilbert space
`L²(ℝ)`, with a field whose Hardy integral is strictly positive.
-/

/-- `L²(ℝ)`: an infinite-dimensional real Hilbert space. -/
abbrev L2Line := MeasureTheory.Lp (α := ℝ) ℝ 2 volume

/-- The `E`-valued theorem at `E = L²(ℝ)`. -/
theorem hardy_L2 {V : ℝ → L2Line} (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hVc : V c = 0) (hVd : V d = 0) :
    (∫ r in c..d, ‖(r⁻¹ : ℝ) • V r‖ ^ 2) ≤ 4 * ∫ r in c..d, ‖deriv V r‖ ^ 2 :=
  hardy_smul hV hc hcd hVc hVd

/-- At `E = L²(ℝ)` the bound holds for a field with a strictly positive Hardy
integral: an infinite-dimensional, genuinely nonzero instance. -/
theorem hardy_L2_nonzero (e : L2Line) (he : e ≠ 0) :
    0 < (∫ r in (1:ℝ)..2, ‖(r⁻¹ : ℝ) • vecFixture e r‖ ^ 2) ∧
      (∫ r in (1:ℝ)..2, ‖(r⁻¹ : ℝ) • vecFixture e r‖ ^ 2)
        ≤ 4 * ∫ r in (1:ℝ)..2, ‖deriv (vecFixture e) r‖ ^ 2 :=
  ⟨vecFixture_hardy_lhs_pos e he, vecFixture_hardy e⟩

/-! ## B3 — the vanishing boundary conditions are load-bearing

The counterexample itself is **not** re-derived: it is
`KWCHardyControls.hardy_needs_boundary_vanishing` from dispatch 005.  Only the
translation of the two integrands into the `r⁻¹ • V r` form is done here.
-/

/-- **B3.**  The `E`-valued bound fails, at `E = ℝ`, for the constant field
`V ≡ 1` on `[1,2]`: zero derivative, strictly positive Hardy integral. -/
theorem vector_hardy_needs_boundary_vanishing :
    ¬ ((∫ R in (1:ℝ)..2, ‖(R⁻¹ : ℝ) • (fun _ : ℝ => (1:ℝ)) R‖ ^ 2)
        ≤ 4 * ∫ R in (1:ℝ)..2, ‖deriv (fun _ : ℝ => (1:ℝ)) R‖ ^ 2) := by
  have hL : (∫ R in (1:ℝ)..2, ‖(R⁻¹ : ℝ) • (fun _ : ℝ => (1:ℝ)) R‖ ^ 2)
      = ∫ R in (1:ℝ)..2, ((fun _ : ℝ => (1:ℝ)) R / R) ^ 2 := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    have hx0 : 0 < x := pos_of_mem one_pos one_le_two x hx
    show ‖(x⁻¹ : ℝ) • (1:ℝ)‖ ^ 2 = ((1:ℝ) / x) ^ 2
    rw [smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), one_div]
  have hR : (∫ R in (1:ℝ)..2, ‖deriv (fun _ : ℝ => (1:ℝ)) R‖ ^ 2)
      = ∫ R in (1:ℝ)..2, (deriv (fun _ : ℝ => (1:ℝ)) R) ^ 2 := by
    simp [deriv_const]
  rw [hL, hR]
  exact KWCHardyControls.hardy_needs_boundary_vanishing

end KWCRadialHardy

/-! ## Audit — every declaration in this file, with its axiom dependencies -/

section Audit

#check @KWCRadialHardy.hardy_smul
#check @KWCRadialHardy.hardy
#check @KWCRadialHardy.hardy_ibp
#check @KWCRadialHardy.vecFixture_hardy
#check @KWCRadialHardy.hardy_L2_nonzero
#check @KWCRadialHardy.vector_hardy_needs_boundary_vanishing

#print axioms KWCRadialHardy.pos_of_mem
#print axioms KWCRadialHardy.hasDerivAt_normSq_div
#print axioms KWCRadialHardy.hardy_ibp
#print axioms KWCRadialHardy.young_real
#print axioms KWCRadialHardy.young_pointwise
#print axioms KWCRadialHardy.hardy
#print axioms KWCRadialHardy.hardy_smul
#print axioms KWCRadialHardy.one_le_two
#print axioms KWCRadialHardy.fixture
#print axioms KWCRadialHardy.fixture_smooth
#print axioms KWCRadialHardy.fixture_nonzero
#print axioms KWCRadialHardy.fixture_hardy
#print axioms KWCRadialHardy.vecFixture
#print axioms KWCRadialHardy.vecFixture_smooth
#print axioms KWCRadialHardy.vecFixture_value
#print axioms KWCRadialHardy.vecFixture_ne_zero
#print axioms KWCRadialHardy.vecFixture_left
#print axioms KWCRadialHardy.vecFixture_right
#print axioms KWCRadialHardy.vecFixture_hardy
#print axioms KWCRadialHardy.vecFixture_hardy_lhs_pos
#print axioms KWCRadialHardy.L2Line
#print axioms KWCRadialHardy.hardy_L2
#print axioms KWCRadialHardy.hardy_L2_nonzero
#print axioms KWCRadialHardy.vector_hardy_needs_boundary_vanishing

end Audit
