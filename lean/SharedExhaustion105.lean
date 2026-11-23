/-
Packet 105 -- frozen parent-owned SHARED sequence module (namespace `KWShared105`).

The frozen B5-L plan fixes the exhaustion sequences BEFORE helper dispatch:

    a105 k = 1 / ((k : ℝ) + 3)      b105 k = 1 - a105 k

Nothing else lives here.  No placeholder theorem, no analytic content and no
reference to any 009/011/090/101/103/104 object: this module is imported by
BOTH helper lanes and by the parent consumer, so it must stay stable.

The `+3` (rather than `+1` or `+2`) is what makes the strict chain
`0 < a105 k < b105 k < 1` hold at EVERY `k : ℕ` including `k = 0`:
`a105 0 = 1/3`, `b105 0 = 2/3`.
-/
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

noncomputable section

namespace KWShared105

/-- Left endpoints of the exhaustion: `1/3, 1/4, 1/5, …  → 0⁺`. -/
noncomputable def a105 (k : ℕ) : ℝ := 1 / ((k : ℝ) + 3)

/-- Right endpoints of the exhaustion: `2/3, 3/4, 4/5, …  → 1⁻`. -/
noncomputable def b105 (k : ℕ) : ℝ := 1 - a105 k

end KWShared105

end
