/-
Packet 060 -- FULL UNMASKED MODE-ONE DENSITY ALGEBRA.

`mode_one_density_algebra060` is the plan's displayed target with U = u, V = v,
Ud = ud, Vd = vd and NO extra premise: it consumes
  * accepted059 `KWDensity059.component1_density059` (C1, staged accepted object),
  * this packet's `component2_density060`, `component3_density060`,
    `component4_density060` (helper lanes A/B/C, integrated here),
  * the repaired scalar partition `KWDensity057.assemble_density057`
    (`density_partition057` and `rhs_partition057` are PROVED there, so no
    conditional assembly remains), and
  * the mask compatibility bridges of `MaskCompatibility060`.
Interior algebraic scope only: arbitrary profile slots, 0 < h < 1, 0 < s,
s^2 = 1 - h^2.  No integration, positivity, endpoint or actual-field claim.
-/
import ComponentOne059
import ComponentTwo060
import ComponentThree060
import ComponentFour060
import MaskCompatibility060

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWBlocks060

open KWDensity055 KWDensity056 KWDensity057 KWDensity058 KWDensity059

theorem mode_one_density_algebra060 (h s : ℝ) (hh : 0 < h) (hh1 : h < 1) (hs : 0 < s)
    (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    density055 h s u v ud vd
      = p055 h * KWProjector054.sqNorm054 (cat055 ud vd)
        + quad055 (V1055 h s) (cat055 u v)
        + quad055 (Td1055 h s) (cat055 u v)
        + 2 * pair055 (cat055 ud vd) (T1055 h s (cat055 u v)) :=
  assemble_density057 h s u v ud vd
    (component1_bridge057 h s u v ud vd (component1_density059 h s hh hh1 hs hsq u v ud vd))
    (component2_bridge060 h s u v ud vd (component2_density060 h s hh hh1 hs hsq u v ud vd))
    (component3_bridge060 h s u v ud vd (component3_density060 h s hh hh1 hs hsq u v ud vd))
    (component4_bridge060 h s u v ud vd (component4_density060 h s hh hh1 hs hsq u v ud vd))

end KWBlocks060
