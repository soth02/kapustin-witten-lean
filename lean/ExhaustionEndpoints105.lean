/-
Packet 105, LANE B -- the exhaustion sequence and the actual current bracket limit.

The frozen parent module `SharedExhaustion105` fixes

    a105 k = 1 / ((k : ℝ) + 3)        b105 k = 1 - a105 k

This lane proves, with NOTHING beyond the pinned Mathlib and the ACCEPTED
`Combined011` (B5-E) endpoint theorems:

  * the strict chain `0 < a105 k < b105 k < 1` at EVERY `k : ℕ`;
  * the two plain limits `a105 → 0`, `b105 → 1` (needed by lane A, whose
    hypothesis block asks for ordinary `nhds` limits);
  * the two ONE-SIDED limits `a105 → 0` within `Ioi 0` and `b105 → 1` within
    `Iio 1` -- the correct sides, matching the accepted endpoint filters;
  * the actual boundary-current bracket limit
    `current009 (b105 k) - current009 (a105 k) → 0`,
    on EXACTLY the seven original-domain binders and no other premise.

`b105` approaches `1` from BELOW and `a105` approaches `0` from ABOVE, so the
composition consumes `current_tendsto_pole011` (filter `𝓝[<] 1`) on the right
endpoint and `current_tendsto_equator011` (filter `𝓝[>] 0`) on the left.  No
value of the current AT an endpoint is ever substituted for a limit.
-/
import SharedExhaustion105
import Combined011

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWExhaustB105

open Filter Topology Set
open KWInteger084
open KWShared105

/-! ### 1.  The strict interval chain, at every `k` -/

/-- `(k : ℝ) + 3` is positive. -/
theorem denom_pos105 (k : ℕ) : (0:ℝ) < (k : ℝ) + 3 := by
  have hk : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Left endpoints are positive. -/
theorem a105_pos105 (k : ℕ) : 0 < a105 k := by
  unfold a105
  exact one_div_pos.2 (denom_pos105 k)

/-- Left endpoints never exceed `1/3` (this is what the `+3` buys). -/
theorem a105_le_third105 (k : ℕ) : a105 k ≤ 1 / 3 := by
  unfold a105
  have hk : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The interval is nonempty at every `k`. -/
theorem a105_lt_b105 (k : ℕ) : a105 k < b105 k := by
  have h := a105_le_third105 k
  unfold b105
  linarith

/-- Right endpoints stay strictly below `1`. -/
theorem b105_lt_one105 (k : ℕ) : b105 k < 1 := by
  have h := a105_pos105 k
  unfold b105
  linarith

/-! ### 2.  The plain limits -/

/-- `a105 → 0`. -/
theorem a105_tendsto_nhds105 : Tendsto a105 atTop (𝓝 (0:ℝ)) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  have h2 := h1.inv_tendsto_atTop
  -- `a105` occurs eta-bare in the goal, so `simp` cannot unfold it in place;
  -- rewrite the function itself first.
  have he : a105 = fun k : ℕ => ((k : ℝ) + 3)⁻¹ := by
    funext k; simp [a105, one_div]
  rw [he]
  simpa [Pi.inv_def] using h2

/-- `b105 → 1`. -/
theorem b105_tendsto_nhds105 : Tendsto b105 atTop (𝓝 (1:ℝ)) := by
  have he : b105 = fun k : ℕ => 1 - a105 k := by funext k; simp [b105]
  rw [he]
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (1:ℝ)) := tendsto_const_nhds
  simpa using hc.sub a105_tendsto_nhds105

/-! ### 3.  The ONE-SIDED limits (correct sides) -/

/-- `a105 → 0` from ABOVE: the filter is `𝓝[>] 0`. -/
theorem a105_tendsto_within105 : Tendsto a105 atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.2
    ⟨a105_tendsto_nhds105, Filter.Eventually.of_forall fun k => a105_pos105 k⟩

/-- `b105 → 1` from BELOW: the filter is `𝓝[<] 1`. -/
theorem b105_tendsto_within105 : Tendsto b105 atTop (𝓝[<] (1:ℝ)) :=
  tendsto_nhdsWithin_iff.2
    ⟨b105_tendsto_nhds105, Filter.Eventually.of_forall fun k => b105_lt_one105 k⟩

/-! ### 4.  The actual boundary-current bracket -/

/-- **Lane B primary.**  The ACTUAL boundary current bracket over the exhaustion
tends to `0`.  The hypothesis block is exactly the seven original-domain binders
of the accepted B5-E statements; no integrability, coefficient, positivity,
boundedness or analytic-class premise is added. -/
theorem current_bracket_tendsto105 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    Tendsto (fun k : ℕ => KWCurrent009.current009 n q r (b105 k)
                - KWCurrent009.current009 n q r (a105 k)) atTop (𝓝 (0:ℝ)) := by
  have hB := (KWCombined011.current_tendsto_pole011 n q hq r hr hn hm).comp
    b105_tendsto_within105
  have hA := (KWCombined011.current_tendsto_equator011 n q hq r hr hn hm).comp
    a105_tendsto_within105
  have h := hB.sub hA
  simpa [Function.comp_def] using h

end KWExhaustB105

end

#check @KWExhaustB105.a105_pos105
#check @KWExhaustB105.a105_lt_b105
#check @KWExhaustB105.b105_lt_one105
#check @KWExhaustB105.a105_tendsto_nhds105
#check @KWExhaustB105.b105_tendsto_nhds105
#check @KWExhaustB105.a105_tendsto_within105
#check @KWExhaustB105.b105_tendsto_within105
#check @KWExhaustB105.current_bracket_tendsto105
#print axioms KWExhaustB105.current_bracket_tendsto105
