/-
Branch zero-compact-density-014 -- Z0-COMP-Lean.

**The ZERO-mode raw compact physical density/current bridge.**

For an actual core pair `q : Pair084` with `PairCore084 q`, a positive sampling
radius `r`, `Mode084 0 q r`, and any compact height window `0 < a < b < 1`:

  * `current009 0 q r` has a genuine derivative at every interior height, equal to
    `profileDensity090 0 q r h - D010 q r h - Ru010 q r h - Rv010 q r h`;
  * the four densities and the current derivative are interval integrable on `a..b`;
  * `∫ profileDensity090 0 = ∫ D010 + ∫ Ru010 + ∫ Rv010 + current009 0 b - current009 0 a`.

The accepted `KWCompact010.actual_compact_density010_of` / `KWExpanded107` chain
carries `hn : 2 ≤ n` and CANNOT be instantiated here, and its integrability
suppliers (review104 / compact-components-011) are high-mode.  So the derivative is
rebuilt from the two accepted JB suppliers `hasDerivAt_JBu009` / `hasDerivAt_JBv009`
(and `hasDerivAt_JX009` for the identically-zero X block), which consume only
`PairCore084` and the interior `0 < h < 1`.  `actual_current_hasDeriv009` is NOT used.

The zero mass term `M010 0` and the zero coupling term `Sterm010 0` vanish
ALGEBRAICALLY from the `m = 0` instance of accepted `actual_profile_jet009`; they
are not dropped by hand.  No Picone `+2 * mass` correction is inserted: the bracket
here is the RAW one, and the oriented boundary difference `J b - J a` is kept.

Integrability comes from continuity on the compact window, using only accepted
suppliers: `KWLaneC090.profileDensity_continuousOn090` (arbitrary integer mode, no
high-mode premise), `KWLaneC090.continuousOn_u/v/du/dv090`, and
`KWRActual102.r_continuous102`.  No integrability, FTC, smoothness or
coefficient-equality premise survives in the primary statement.

Full-interval endpoint limits are explicitly OUT of scope for this packet.
-/
import CompactData010
import ProfileRegularity090
import RActual102
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWZeroCompact014

open MeasureTheory intervalIntegral Finset
open KWPhysK2096 KWProfileData090 KWData086 KWInteger084
open KWJet009 KWCurrent009 KWCompact010

/-! ### 1. The zero-mode interior derivative of the actual current -/

/-- The accepted JB/JX suppliers, assembled at `n = 0`.  `hasDerivAt_JBu009`,
`hasDerivAt_JBv009` and `hasDerivAt_JX009` require only `PairCore084` and the
ORIGINAL interior `0 < h < 1`; no `2 ≤ n` hypothesis is available or used. -/
theorem zero_current_hasDeriv014 (q : Pair084) (r h : ℝ) (hq : PairCore084 q)
    (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => current009 0 q r t)
      (2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + 2 * ((0 : ℤ) : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
            - Qf009 (du086 q r h) (X096 h) (vMer086 q r h))
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)
        + 2 * ((0 : ℤ) : ℝ) * Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h)) h := by
  have HBu := hasDerivAt_JBu009 q hq r h0 h1
  have HBv := hasDerivAt_JBv009 q hq r h0 h1
  have HX := (hasDerivAt_JX009 q hq r h0 h1).const_mul (2 * ((0 : ℤ) : ℝ))
  have H := (HBu.add HBv).add HX
  have hval :
      (2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
          + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h))
        + (2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
          + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h))
        + 2 * ((0 : ℤ) : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
            - Qf009 (du086 q r h) (X096 h) (vMer086 q r h)
            + Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h))
      = 2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + 2 * ((0 : ℤ) : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
            - Qf009 (du086 q r h) (X096 h) (vMer086 q r h))
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)
        + 2 * ((0 : ℤ) : ℝ) * Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h) := by
    ring
  rw [← hval]
  exact H

/-- **Z0-COMP clause 1.**  The literal interior derivative identity at mode zero.
The zero mass and zero coupling terms of the accepted `m = 0` jet cancel
algebraically, so exactly `D010 + Ru010 + Rv010` is subtracted -- no `M010`, no
`Sterm010`, and no Picone `+2 * mass`. -/
theorem zero_current_derivative014 (q : Pair084) (r h : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hmode : Mode084 0 q r)
    (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => current009 0 q r t)
      (profileDensity090 0 q r h - D010 q r h - Ru010 q r h - Rv010 q r h) h := by
  have hval :
      profileDensity090 0 q r h - D010 q r h - Ru010 q r h - Rv010 q r h
        = 2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
          + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
          + 2 * ((0 : ℤ) : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
              - Qf009 (du086 q r h) (X096 h) (vMer086 q r h))
          + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
          + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)
          + 2 * ((0 : ℤ) : ℝ) * Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h) := by
    simp only [D010, Ru010, Rv010,
      actual_profile_jet009 0 q r h h0 h1, Q009_eq_Qf009, Qf_R010]
    push_cast
    ring
  rw [hval]
  exact zero_current_hasDeriv014 q r h hq h0 h1

/-! ### 2. Compact continuity of the four zero-mode densities -/

theorem uIcc_subset014 {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le hab.le]
  exact fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩

theorem continuousOn_p014 : ContinuousOn (fun h : ℝ => p096 h) (Set.Ioo (0 : ℝ) 1) := by
  have h : ContinuousOn (fun h : ℝ => 1 - h ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  exact h

theorem continuousOn_D014 (q : Pair084) (hq : PairCore084 q) (r : ℝ) :
    ContinuousOn (fun h : ℝ => D010 q r h) (Set.Ioo (0 : ℝ) 1) := by
  simp only [D010]
  refine continuousOn_p014.mul ?_
  refine (continuousOn_finset_sum Finset.univ fun i _ => ?_).add
    (continuousOn_finset_sum Finset.univ fun i _ => ?_)
  · exact (KWLaneC090.continuousOn_du090 q hq r i).pow 2
  · exact (KWLaneC090.continuousOn_dv090 q hq r i).pow 2

/-- The `R096` pairing of any two `Ioo 0 1`-continuous vector fields is continuous. -/
theorem continuousOn_Rpair014 {x y : ℝ → Fin 24 → ℝ}
    (hx : ∀ i : Fin 24, ContinuousOn (fun h : ℝ => x h i) (Set.Ioo (0 : ℝ) 1))
    (hy : ∀ i : Fin 24, ContinuousOn (fun h : ℝ => y h i) (Set.Ioo (0 : ℝ) 1)) :
    ContinuousOn (fun h : ℝ => Qf009 (x h) (R096 h) (y h)) (Set.Ioo (0 : ℝ) 1) := by
  simp only [Qf009]
  refine continuousOn_finset_sum Finset.univ fun i _ => ?_
  refine continuousOn_finset_sum Finset.univ fun j _ => ?_
  exact ((hx i).mul (KWRActual102.r_continuous102 i j)).mul (hy j)

theorem continuousOn_Ru014 (q : Pair084) (hq : PairCore084 q) (r : ℝ) :
    ContinuousOn (fun h : ℝ => Ru010 q r h) (Set.Ioo (0 : ℝ) 1) := by
  simp only [Ru010]
  exact continuousOn_Rpair014 (fun i => KWLaneC090.continuousOn_u090 q hq r i)
    (fun i => KWLaneC090.continuousOn_u090 q hq r i)

theorem continuousOn_Rv014 (q : Pair084) (hq : PairCore084 q) (r : ℝ) :
    ContinuousOn (fun h : ℝ => Rv010 q r h) (Set.Ioo (0 : ℝ) 1) := by
  simp only [Rv010]
  exact continuousOn_Rpair014 (fun i => KWLaneC090.continuousOn_v090 q hq r i)
    (fun i => KWLaneC090.continuousOn_v090 q hq r i)

/-! ### 3. The compact integrabilities -/

theorem integrable_f014 (q : Pair084) (hq : PairCore084 q) (r a b : ℝ) (hr : 0 < r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IntervalIntegrable (fun h : ℝ => profileDensity090 0 q r h) volume a b :=
  ((KWLaneC090.profileDensity_continuousOn090 q hq 0 r hr).mono
    (uIcc_subset014 ha hab hb)).intervalIntegrable

theorem integrable_D014 (q : Pair084) (hq : PairCore084 q) (r a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IntervalIntegrable (fun h : ℝ => D010 q r h) volume a b :=
  ((continuousOn_D014 q hq r).mono (uIcc_subset014 ha hab hb)).intervalIntegrable

theorem integrable_Ru014 (q : Pair084) (hq : PairCore084 q) (r a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IntervalIntegrable (fun h : ℝ => Ru010 q r h) volume a b :=
  ((continuousOn_Ru014 q hq r).mono (uIcc_subset014 ha hab hb)).intervalIntegrable

theorem integrable_Rv014 (q : Pair084) (hq : PairCore084 q) (r a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IntervalIntegrable (fun h : ℝ => Rv010 q r h) volume a b :=
  ((continuousOn_Rv014 q hq r).mono (uIcc_subset014 ha hab hb)).intervalIntegrable

/-- The current derivative inherits integrability from the other four, via the
pointwise clause-1 identity on the window. -/
theorem integrable_derivJ014 (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hmode : Mode084 0 q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IntervalIntegrable (fun h : ℝ => deriv (fun t : ℝ => current009 0 q r t) h) volume a b := by
  refine (((((integrable_f014 q hq r a b hr ha hab hb).sub
    (integrable_D014 q hq r a b ha hab hb)).sub
    (integrable_Ru014 q hq r a b ha hab hb)).sub
    (integrable_Rv014 q hq r a b ha hab hb))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hab.le] at hx
  exact ((zero_current_derivative014 q r x hq hr hmode
    (ha.trans hx.1) (lt_of_le_of_lt hx.2 hb)).deriv).symm

/-! ### 4. The Z0-COMP consumer -/

/-- **Z0-COMP clause 3.**  The raw zero-mode compact density identity, with the
oriented boundary bracket `current009 0 q r b - current009 0 q r a` KEPT. -/
theorem zero_compact_identity014 (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hmode : Mode084 0 q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∫ h in a..b, profileDensity090 0 q r h)
      = (∫ h in a..b, D010 q r h) + (∫ h in a..b, Ru010 q r h)
        + (∫ h in a..b, Rv010 q r h)
        + current009 0 q r b - current009 0 q r a := by
  have hf := integrable_f014 q hq r a b hr ha hab hb
  have hD := integrable_D014 q hq r a b ha hab hb
  have hRu := integrable_Ru014 q hq r a b ha hab hb
  have hRv := integrable_Rv014 q hq r a b ha hab hb
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => current009 0 q r t)
        (profileDensity090 0 q r x - D010 q r x - Ru010 q r x - Rv010 q r x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact zero_current_derivative014 q r x hq hr hmode
      (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)
  have hint : IntervalIntegrable
      (fun h : ℝ => profileDensity090 0 q r h - D010 q r h - Ru010 q r h - Rv010 q r h)
      volume a b := ((hf.sub hD).sub hRu).sub hRv
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [integral_sub ((hf.sub hD).sub hRu) hRv, integral_sub (hf.sub hD) hRu,
    integral_sub hf hD] at key
  linarith [key]

/-- **Z0-COMP primary.**  On the ORIGINAL zero-mode domain `PairCore084 q`,
`0 < r`, `Mode084 0 q r` and any compact window `0 < a < b < 1`: the literal
interior derivative identity, the five compact integrabilities, and the raw
compact density identity with its oriented boundary bracket.  No smoothness,
FTC, integrability or coefficient-equality premise is supplied. -/
theorem actual_zero_compact_density014 (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hmode : Mode084 0 q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∀ h : ℝ, 0 < h → h < 1 →
        HasDerivAt (fun t : ℝ => current009 0 q r t)
          (profileDensity090 0 q r h - D010 q r h - Ru010 q r h - Rv010 q r h) h)
      ∧ IntervalIntegrable (fun h : ℝ => profileDensity090 0 q r h) volume a b
      ∧ IntervalIntegrable (fun h : ℝ => D010 q r h) volume a b
      ∧ IntervalIntegrable (fun h : ℝ => Ru010 q r h) volume a b
      ∧ IntervalIntegrable (fun h : ℝ => Rv010 q r h) volume a b
      ∧ IntervalIntegrable
          (fun h : ℝ => deriv (fun t : ℝ => current009 0 q r t) h) volume a b
      ∧ (∫ h in a..b, profileDensity090 0 q r h)
          = (∫ h in a..b, D010 q r h) + (∫ h in a..b, Ru010 q r h)
            + (∫ h in a..b, Rv010 q r h)
            + current009 0 q r b - current009 0 q r a :=
  ⟨fun h h0 h1 => zero_current_derivative014 q r h hq hr hmode h0 h1,
   integrable_f014 q hq r a b hr ha hab hb,
   integrable_D014 q hq r a b ha hab hb,
   integrable_Ru014 q hq r a b ha hab hb,
   integrable_Rv014 q hq r a b ha hab hb,
   integrable_derivJ014 q r a b hq hr hmode ha hab hb,
   zero_compact_identity014 q r a b hq hr hmode ha hab hb⟩

end KWZeroCompact014

end

#check @KWZeroCompact014.zero_current_derivative014
#check @KWZeroCompact014.zero_compact_identity014
#check @KWZeroCompact014.actual_zero_compact_density014
#print axioms KWZeroCompact014.zero_current_hasDeriv014
#print axioms KWZeroCompact014.zero_current_derivative014
#print axioms KWZeroCompact014.zero_compact_identity014
#print axioms KWZeroCompact014.actual_zero_compact_density014
