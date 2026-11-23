/-
Branch combined-current-endpoints-011 (B5-E): COMBINE the actual current
endpoint limits.

The accepted children supply the two halves of the actual boundary current
separately.  This module proves, on the ORIGINAL six hypotheses
`(n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n)
(hm : Mode084 n q r)`:

  1. the LITERAL interior split   current009 n q r h = JB007 q r h + JX007 n q r h
     (in fact valid at every real `h`: it is a finite-sum regrouping, so no
     domain premise is consumed);
  2. the pole endpoint limit      current009 → 0  along  𝓝[<] 1;
  3. the equatorial endpoint limit current009 → 0  along  𝓝[>] 0;
  4. one COMMON collar `Ioo 0 δ` on which `current009`, `JB007` AND `JX007`
     each vanish identically, with `δ = min δ_B δ_X` -- the MINIMUM of the two
     independently accepted collar widths, never the maximum.

Suppliers actually used (nothing else is assumed):
  * `KWCurrent009.current009`                        -- accepted 009 (Child D), definition only
  * `KWBCurrent007.actual_B_current_endpoints007`    -- accepted B3/007 primary
  * `KWXCurrent007.actual_x_current007`              -- accepted B2/007 primary
No new compact-integrability premise, no `ClassT093` premise, no coefficient
equality and no boundedness hypothesis appears in any statement below.
-/
import Current009
import BCurrent007
import XCurrent007

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWCombined011

open Set Filter Topology
open KWInteger084 KWData086 KWPhysK2096

/-! ### 1.  The literal finite-sum split -/

/-- Regrouping a doubly-indexed sum of a sum. -/
theorem sum2_split011 (F G : Fin 24 → Fin 24 → ℝ) :
    (∑ i : Fin 24, ∑ j : Fin 24, (F i j + G i j))
      = (∑ i : Fin 24, ∑ j : Fin 24, F i j) + (∑ i : Fin 24, ∑ j : Fin 24, G i j) := by
  simp [Finset.sum_add_distrib]

/-- **The literal split.**  The accepted Child D current is exactly the accepted
`B`-current plus the accepted `X`-current, pointwise and with NO hypothesis. -/
theorem current_split011 (n : ℤ) (q : Pair084) (r h : ℝ) :
    KWCurrent009.current009 n q r h
      = KWBCurrent007.JB007 q r h + KWXCurrent007.JX007 n q r h := by
  unfold KWCurrent009.current009 KWBCurrent007.JB007 KWXCurrent007.JX007
    KWCurrent009.Qf009
  rw [sum2_split011]

/-! ### 2.  The two endpoint limits and the common collar -/

/-- **Pole endpoint.**  The combined current tends to `0` along `𝓝[<] 1`. -/
theorem current_tendsto_pole011
    (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    Tendsto (fun h : ℝ => KWCurrent009.current009 n q r h)
      (nhdsWithin 1 (Set.Iio (1:ℝ))) (nhds 0) := by
  obtain ⟨hB, -, -⟩ :=
    KWBCurrent007.actual_B_current_endpoints007 n q hq r hr hn hm
  obtain ⟨hX, -⟩ := KWXCurrent007.actual_x_current007 n q hq r hr hn hm
  have hsum := hB.add hX
  rw [add_zero] at hsum
  exact hsum.congr (fun x => (current_split011 n q r x).symm)

/-- **The COMMON collar.**  `δ = min δ_B δ_X`, and on `Ioo 0 δ` BOTH accepted
currents vanish, hence so does the combined one.  Using the maximum of the two
independently accepted widths would not justify either vanishing claim. -/
theorem current_common_collar011
    (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0:ℝ) δ,
      KWBCurrent007.JB007 q r h = 0 ∧ KWXCurrent007.JX007 n q r h = 0
        ∧ KWCurrent009.current009 n q r h = 0 := by
  obtain ⟨-, ⟨δB, hB0, hB1, hBz⟩, -⟩ :=
    KWBCurrent007.actual_B_current_endpoints007 n q hq r hr hn hm
  obtain ⟨-, ⟨δX, hX0, hX1, hXz⟩⟩ :=
    KWXCurrent007.actual_x_current007 n q hq r hr hn hm
  refine ⟨min δB δX, lt_min hB0 hX0, lt_of_le_of_lt (min_le_left _ _) hB1, ?_⟩
  intro h hh
  have hhB : h ∈ Set.Ioo (0:ℝ) δB :=
    ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left _ _)⟩
  have hhX : h ∈ Set.Ioo (0:ℝ) δX :=
    ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right _ _)⟩
  refine ⟨hBz h hhB, hXz h hhX, ?_⟩
  rw [current_split011, hBz h hhB, hXz h hhX, add_zero]

/-- **Equatorial endpoint.**  The combined current tends to `0` along `𝓝[>] 0`;
it is in fact eventually identically `0` there. -/
theorem current_tendsto_equator011
    (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    Tendsto (fun h : ℝ => KWCurrent009.current009 n q r h)
      (nhdsWithin 0 (Set.Ioi (0:ℝ))) (nhds 0) := by
  obtain ⟨δ, hδ0, -, hz⟩ := current_common_collar011 n q hq r hr hn hm
  have hmem : Set.Ioo (0:ℝ) δ ∈ nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ)) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_refl (0:ℝ), hδ0⟩
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hmem] with h hh
  exact ((hz h hh).2.2).symm

/-! ### 3.  The B5-E primary event -/

/-- **P011, the frozen primary event.**  On exactly the SIX ORIGINAL hypotheses:
the interior split, both one-sided zero endpoint limits, and one common collar
on which every piece vanishes. -/
theorem actual_combined_current_endpoints011
    (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    (∀ h : ℝ, 0 < h → h < 1 →
        KWCurrent009.current009 n q r h
          = KWBCurrent007.JB007 q r h + KWXCurrent007.JX007 n q r h)
      ∧ Tendsto (fun h : ℝ => KWCurrent009.current009 n q r h)
          (nhdsWithin 1 (Set.Iio (1:ℝ))) (nhds 0)
      ∧ Tendsto (fun h : ℝ => KWCurrent009.current009 n q r h)
          (nhdsWithin 0 (Set.Ioi (0:ℝ))) (nhds 0)
      ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0:ℝ) δ,
          KWBCurrent007.JB007 q r h = 0 ∧ KWXCurrent007.JX007 n q r h = 0
            ∧ KWCurrent009.current009 n q r h = 0 :=
  ⟨fun h _ _ => current_split011 n q r h,
   current_tendsto_pole011 n q hq r hr hn hm,
   current_tendsto_equator011 n q hq r hr hn hm,
   current_common_collar011 n q hq r hr hn hm⟩

/-! ### 4.  Controls -/

/-- **CONTROL 1 (the `2n` is retained).**  The mixed `X` block of the split
really carries the mode factor: `JX007 n = n * JX007 1`.  A split that dropped
`2n`, or fixed it at `1`, would therefore be a DIFFERENT identity whenever the
mixed sum and `n - 1` are nonzero. -/
theorem control_JX_carries_2n011 (n : ℤ) (q : Pair084) (r h : ℝ) :
    KWXCurrent007.JX007 n q r h = (n : ℝ) * KWXCurrent007.JX007 1 q r h := by
  unfold KWXCurrent007.JX007
  push_cast
  ring

/-- **CONTROL 2 (the split is not vacuous in `n`).**  The difference between the
true current and the `n`-free mutation is exactly `(2n - 2)` times the mixed
sum, so the identity of `current_split011` is not an artefact of the mixed block
being ignorable. -/
theorem control_mutation_gap011 (n : ℤ) (q : Pair084) (r h : ℝ) :
    KWCurrent009.current009 n q r h
        - (KWBCurrent007.JB007 q r h + KWXCurrent007.JX007 1 q r h)
      = (2 * (n : ℝ) - 2)
          * ∑ i : Fin 24, ∑ j : Fin 24,
              vMer086 q r h i * X096 h i j * uMer086 q r h j := by
  rw [current_split011]
  unfold KWXCurrent007.JX007
  push_cast
  ring

/-- **CONTROL 3 (minimum, not maximum).**  For any two collar widths the
intersection of the two vanishing sets is governed by the MINIMUM: `Ioo 0
(min a b)` sits inside both, whereas `Ioo 0 (max a b)` does not in general. -/
theorem control_min_collar011 (a b : ℝ) :
    Set.Ioo (0:ℝ) (min a b) ⊆ Set.Ioo (0:ℝ) a ∩ Set.Ioo (0:ℝ) b := by
  intro x hx
  exact ⟨⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩,
         ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩⟩

end KWCombined011

#check @KWCombined011.current_split011
#check @KWCombined011.current_tendsto_pole011
#check @KWCombined011.current_tendsto_equator011
#check @KWCombined011.current_common_collar011
#check @KWCombined011.actual_combined_current_endpoints011
#print axioms KWCombined011.actual_combined_current_endpoints011
#print axioms KWCombined011.current_split011
#print axioms KWCombined011.control_JX_carries_2n011
#print axioms KWCombined011.control_mutation_gap011
