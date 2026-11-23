import EnergyData085

/-! # Packet 112: the conditional diagonal energy bridge

`core_of_full` certifies, in Lean, the accepted-110 written argument: a supplied sign of the
literal pair energy `KWEnergy085.E085` on every actual core pair implies the literal core
target `KWAngularCoreEnergy.CoreEnergyNonneg` (022:42-43).

The ONLY mathematical premise is `hfull`.  Nothing here proves `hfull`; no held 029 result,
no 043 physical estimate, no unconditional sign and no existence statement is used or claimed.
The proof applies `hfull` to the diagonal pair `(v, v)` with the core proof `⟨hv, hv⟩` at the
same radius `r`, `hr`; `E085` on that pair unfolds definitionally to
`Q (corePoint hv hr) + Q (corePoint hv hr)`, and `0 ≤ a + a` gives `0 ≤ a` in `ℝ`. -/

set_option autoImplicit false

noncomputable section

namespace KWCoreConditional112

open KWA3StaticSlices KWA3SliceCore

/-- **Conditional diagonal bridge.**  Sole premise `hfull`: the literal pair energy is
nonnegative on every actual core pair at every positive radius.  Conclusion: the literal
frozen core target `CoreEnergyNonneg`, i.e. `0 ≤ Q (corePoint hv hr)` for every original
`v : SliceCorrection`, `hv : SliceCore v`, `r : ℝ`, `hr : 0 < r`. -/
theorem core_of_full
    (hfull : ∀ (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
      (r : ℝ) (hr : 0 < r), 0 ≤ KWEnergy085.E085 q hq r hr) :
    KWAngularCoreEnergy.CoreEnergyNonneg := by
  unfold KWAngularCoreEnergy.CoreEnergyNonneg
  intro v hv r hr
  -- `E085 (v, v) ⟨hv, hv⟩ r hr` is definitionally `Q (corePoint hv hr) + Q (corePoint hv hr)`:
  -- alias unfolding of `Pair084`/`PairCore084`, the definition of `E085`, and the projections
  -- of the pair `(v, v)` and of the conjunction `⟨hv, hv⟩` (110 PROOF §4, Step 1).
  have h2 : 0 ≤ KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hr) :=
    hfull (v, v) ⟨hv, hv⟩ r hr
  -- `0 ≤ a + a → 0 ≤ a` in the ordered field `ℝ` (110 PROOF §4, Step 3).
  linarith

end KWCoreConditional112

#check @KWCoreConditional112.core_of_full
#print axioms KWCoreConditional112.core_of_full
