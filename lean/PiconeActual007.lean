/-
Branch actual-picone-integral-007, owned module (B1).

Stage A: the k = 0 compact Picone identity applied at an ARBITRARY actual
coordinate, with every derivative/continuity binder discharged from the accepted
093 admission, plus the three square-integrability facts on `Ioo 0 1` obtained
from the accepted 004 weighted products.
-/
import PiconeIntegral053
import ActualIntegrals004

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWPicone007

open KWPicone053
open KWInteger084
open KWData086
open KWHigh093
open KWIntegrability004

/-! ### 0. Bounded multiplier -/

/-- A bounded continuous multiplier preserves `IntegrableOn` on a measurable set. -/
theorem bdd_mul_integrableOn007 {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : ContinuousOn g s) {c : ℝ}
    (hb : ∀ x ∈ s, |g x| ≤ c) :
    IntegrableOn (fun x => g x * f x) s volume := by
  refine MeasureTheory.Integrable.bdd_mul' (c := c) hf ?_ ?_
  · exact (hg.aestronglyMeasurable hs)
  · filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
    simpa [Real.norm_eq_abs] using hb x hx

/-! ### 1. The compact identity at an arbitrary smooth profile -/

/-- The `k = 0` compact-interval identity, stated in the literal target shape
`(1-h^2)`, `Fd - F/h`, `2 F^2`, `(1-h^2)/h`.  Only ONE clause is assumed:
`ContDiffOn ℝ ⊤ F (Ioo 0 1)`; continuity of `F`, continuity of `deriv F` and
`HasDerivAt F (deriv F h) h` on `Icc a b` are all discharged here. -/
theorem compact_identity007 (F : ℝ → ℝ)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (0:ℝ) 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ h in a..b, (1 - h ^ 2) * (deriv F h) ^ 2)
      = (∫ h in a..b, ((1 - h ^ 2) * (deriv F h - F h / h) ^ 2 + 2 * (F h) ^ 2))
        + ((1 - b ^ 2) / b * (F b) ^ 2 - (1 - a ^ 2) / a * (F a) ^ 2) := by
  have hsub : Set.Icc a b ⊆ Set.Ioo (0:ℝ) 1 := by
    intro x hx
    exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hsplit := (contDiffOn_infty_iff_deriv_of_isOpen (isOpen_Ioo (a := (0:ℝ)) (b := 1))).1 hFc
  have hz : ContinuousOn F (Set.Icc a b) := hFc.continuousOn.mono hsub
  have hzd : ContinuousOn (deriv F) (Set.Icc a b) := hsplit.2.continuousOn.mono hsub
  have hderiv : ∀ h ∈ Set.Icc a b, HasDerivAt F (deriv F h) h := by
    intro h hh
    have hmem : h ∈ Set.Ioo (0:ℝ) 1 := hsub hh
    have hnhds : Set.Ioo (0:ℝ) 1 ∈ nhds h := isOpen_Ioo.mem_nhds hmem
    exact ((hsplit.1 h hmem).differentiableAt hnhds).hasDerivAt
  have key := scalar_compact_identity053_zero ha hab hb hz hzd hderiv
  simp only [p053, alpha053, lambda053, beta053] at key
  rw [key]
  congr 1
  · refine intervalIntegral.integral_congr ?_
    intro h _
    simp only
    ring
  · ring

/-! ### 2. The actual profile clauses, extracted once from the 093 admission -/

section Actual

variable (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
  (hn : 2 ≤ n) (hm : Mode084 n p r)

include hp hr hn hm in
/-- The four exposed clauses of the accepted 093 admission, re-packaged in the
`profile004` / `profileDeriv004` names used by this packet. -/
theorem actual_clauses007 :
    ∃ δ C ρ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ (e : Bool) (k : Fin 24),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => profile004 e p r h k) (Set.Ioo (0:ℝ) 1)) ∧
      (∀ (e : Bool) (k : Fin 24), ∀ h ∈ Set.Ioo (0:ℝ) δ, profile004 e p r h k = 0) ∧
      (∀ (e : Bool) (k : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
        |profile004 e p r h k| ≤ C * s093 h) := by
  obtain ⟨-, hcd, hcol, hbnd, -, -, -⟩ :=
    KWHighJoin093.high_mode_actual_admission093 n p hp r hr hn hm
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := hcol
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbnd⟩ := hbnd
  refine ⟨δ, C, ρ, hδ0, hδ1, hC, hρ0, hρ1, ?_, ?_, ?_⟩
  · intro e k; cases e
    · simpa only [profile004_false] using (hcd k).1
    · simpa only [profile004_true] using (hcd k).2
  · intro e k h hh; cases e
    · rw [profile004_false]; exact (hcol h hh k).1
    · rw [profile004_true]; exact (hcol h hh k).2
  · intro e k h hh; cases e
    · rw [profile004_false]; exact (hbnd h hh k).1
    · rw [profile004_true]; exact (hbnd h hh k).2.1

/-! ### 3. The three square-integrability facts on `Ioo 0 1` -/

include hp hr hn hm in
/-- `(1-h^2) * Fd^2` is integrable on `Ioo 0 1` (clause 1 of `P004` at `a = 0`). -/
theorem sq_deriv_integrable007 (e : Bool) (k : Fin 24) :
    IntegrableOn
      (fun h : ℝ => (1 - h ^ 2) * (profileDeriv004 e p r h k) ^ 2) (Set.Ioo (0:ℝ) 1) volume := by
  refine ((actual_weighted_products004 n p hp r hr hn hm 0 e e k k).1).congr_fun
    ?_ measurableSet_Ioo
  intro x _
  simp only [pow_zero, div_one]
  ring

include hp hr hn hm in
/-- `F^2` is integrable on `Ioo 0 1` (the `+2` mass term). -/
theorem sq_value_integrable007 (e : Bool) (k : Fin 24) :
    IntegrableOn (fun h : ℝ => (profile004 e p r h k) ^ 2) (Set.Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, C, ρ, hδ0, hδ1, hC, hρ0, hρ1, hcd, hcol, hbnd⟩ :=
    actual_clauses007 n p hp r hr hn hm
  have h := plain_product_generic004
    (fun h : ℝ => profile004 e p r h k) (fun h : ℝ => profile004 e p r h k)
    δ C ρ (hcd e k) (hcd e k) hδ0 hδ1 (hcol e k) (hcol e k) hC hρ0 hρ1
    (hbnd e k) (hbnd e k)
  refine h.congr_fun ?_ measurableSet_Ioo
  intro x _
  ring

include hp hr hn hm in
/-- **The square integrand.**  `(1-h^2) * (Fd - F/h)^2` is integrable on `Ioo 0 1`,
proved by expanding into the three accepted weighted products (`a = 0, 1, 2`) and
absorbing the extra powers of `(1-h^2)` as a bounded multiplier. -/
theorem sq_shift_integrable007 (e : Bool) (k : Fin 24) :
    IntegrableOn
      (fun h : ℝ => (1 - h ^ 2) *
        (profileDeriv004 e p r h k - profile004 e p r h k / h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume := by
  have hbdd : ∀ x ∈ Set.Ioo (0:ℝ) 1, |1 - x ^ 2| ≤ 1 := by
    intro x hx
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  have hbdd2 : ∀ x ∈ Set.Ioo (0:ℝ) 1, |(1 - x ^ 2) ^ 2| ≤ 1 := by
    intro x hx
    have h0 : (0:ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : (1 : ℝ) - x ^ 2 ≤ 1 := by nlinarith [hx.1]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [h0, h1]
  have hcont : ContinuousOn (fun x : ℝ => 1 - x ^ 2) (Set.Ioo (0:ℝ) 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  have hcont2 : ContinuousOn (fun x : ℝ => (1 - x ^ 2) ^ 2) (Set.Ioo (0:ℝ) 1) :=
    (((continuous_const.sub (continuous_pow 2))).pow 2).continuousOn
  -- term 1 : (1-h^2) * Fd^2
  have t1 := sq_deriv_integrable007 n p hp r hr hn hm e k
  -- term 2 : (1-h^2) * F * Fd / h
  have t2raw := (actual_weighted_products004 n p hp r hr hn hm 1 e e k k).2.2
  simp only [pow_one] at t2raw
  have t2 : IntegrableOn
      (fun h : ℝ => (1 - h ^ 2) *
        (profile004 e p r h k * profileDeriv004 e p r h k / h)) (Set.Ioo (0:ℝ) 1) volume :=
    bdd_mul_integrableOn007 measurableSet_Ioo t2raw hcont hbdd
  -- term 3 : (1-h^2) * F^2 / h^2
  have t3raw := (actual_weighted_products004 n p hp r hr hn hm 2 e e k k).2.1
  have t3 : IntegrableOn
      (fun h : ℝ => (1 - h ^ 2) ^ 2 *
        (profile004 e p r h k * profile004 e p r h k / ((1 - h ^ 2) * h ^ 2)))
      (Set.Ioo (0:ℝ) 1) volume :=
    bdd_mul_integrableOn007 measurableSet_Ioo t3raw hcont2 hbdd2
  have hsum : IntegrableOn
      (fun h : ℝ => (1 - h ^ 2) * (profileDeriv004 e p r h k) ^ 2
        - 2 * ((1 - h ^ 2) * (profile004 e p r h k * profileDeriv004 e p r h k / h))
        + (1 - h ^ 2) ^ 2 *
            (profile004 e p r h k * profile004 e p r h k / ((1 - h ^ 2) * h ^ 2)))
      (Set.Ioo (0:ℝ) 1) volume := (t1.sub (t2.const_mul 2)).add t3
  refine hsum.congr_fun ?_ measurableSet_Ioo
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  field_simp
  ring

end Actual

end KWPicone007

#check @KWPicone007.compact_identity007
#check @KWPicone007.sq_shift_integrable007
