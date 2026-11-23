/-
Packet 060 -- MASK COMPATIBILITY: the packet-060 literal block masks agree with the
original assembly halves `uC057 c` / `vC057 c` of the (repaired, proof-only)
ScalarPartition060 at indices c = 1, 2, 3, exactly as accepted057
`component1_mask_compat057` does for index 0 and the accepted056 masks.  Each
`componentj_bridge060` then transports a block identity stated on the literal
masks to the `hC(j-1)` hypothesis shape consumed by `assemble_density057`.
Imports: ScalarPartition060 (namespace KWDensity057, definitions unchanged) and
BlockMasks060.  No block theorem is assumed here.
-/
import ScalarPartition060
import BlockMasks060

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWBlocks060

open KWDensity055 KWDensity056 KWDensity057

theorem component2_mask_compat060 (u v : Fin 24 → ℝ) :
    uC057 1 u v = maskU2060 u ∧ vC057 1 u v = maskV2060 v := by
  constructor
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

theorem component2_bridge060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ)
    (hCj : density055 h s (maskU2060 u) (maskV2060 v) (maskU2060 ud) (maskV2060 vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (maskU2060 ud) (maskV2060 vd))
        + quad055 (V1055 h s) (cat055 (maskU2060 u) (maskV2060 v))
        + quad055 (Td1055 h s) (cat055 (maskU2060 u) (maskV2060 v))
        + 2 * pair055 (cat055 (maskU2060 ud) (maskV2060 vd))
              (T1055 h s (cat055 (maskU2060 u) (maskV2060 v)))) :
    density055 h s (uC057 1 u v) (vC057 1 u v) (uC057 1 ud vd) (vC057 1 ud vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (uC057 1 ud vd) (vC057 1 ud vd))
        + quad055 (V1055 h s) (cat055 (uC057 1 u v) (vC057 1 u v))
        + quad055 (Td1055 h s) (cat055 (uC057 1 u v) (vC057 1 u v))
        + 2 * pair055 (cat055 (uC057 1 ud vd) (vC057 1 ud vd))
              (T1055 h s (cat055 (uC057 1 u v) (vC057 1 u v))) := by
  rw [(component2_mask_compat060 u v).1, (component2_mask_compat060 u v).2,
    (component2_mask_compat060 ud vd).1, (component2_mask_compat060 ud vd).2]
  exact hCj

theorem component3_mask_compat060 (u v : Fin 24 → ℝ) :
    uC057 2 u v = maskU3060 u ∧ vC057 2 u v = maskV3060 v := by
  constructor
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

theorem component3_bridge060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ)
    (hCj : density055 h s (maskU3060 u) (maskV3060 v) (maskU3060 ud) (maskV3060 vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (maskU3060 ud) (maskV3060 vd))
        + quad055 (V1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + quad055 (Td1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + 2 * pair055 (cat055 (maskU3060 ud) (maskV3060 vd))
              (T1055 h s (cat055 (maskU3060 u) (maskV3060 v)))) :
    density055 h s (uC057 2 u v) (vC057 2 u v) (uC057 2 ud vd) (vC057 2 ud vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (uC057 2 ud vd) (vC057 2 ud vd))
        + quad055 (V1055 h s) (cat055 (uC057 2 u v) (vC057 2 u v))
        + quad055 (Td1055 h s) (cat055 (uC057 2 u v) (vC057 2 u v))
        + 2 * pair055 (cat055 (uC057 2 ud vd) (vC057 2 ud vd))
              (T1055 h s (cat055 (uC057 2 u v) (vC057 2 u v))) := by
  rw [(component3_mask_compat060 u v).1, (component3_mask_compat060 u v).2,
    (component3_mask_compat060 ud vd).1, (component3_mask_compat060 ud vd).2]
  exact hCj

theorem component4_mask_compat060 (u v : Fin 24 → ℝ) :
    uC057 3 u v = maskU4060 u ∧ vC057 3 u v = maskV4060 v := by
  constructor
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

theorem component4_bridge060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ)
    (hCj : density055 h s (maskU4060 u) (maskV4060 v) (maskU4060 ud) (maskV4060 vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (maskU4060 ud) (maskV4060 vd))
        + quad055 (V1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + quad055 (Td1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + 2 * pair055 (cat055 (maskU4060 ud) (maskV4060 vd))
              (T1055 h s (cat055 (maskU4060 u) (maskV4060 v)))) :
    density055 h s (uC057 3 u v) (vC057 3 u v) (uC057 3 ud vd) (vC057 3 ud vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (uC057 3 ud vd) (vC057 3 ud vd))
        + quad055 (V1055 h s) (cat055 (uC057 3 u v) (vC057 3 u v))
        + quad055 (Td1055 h s) (cat055 (uC057 3 u v) (vC057 3 u v))
        + 2 * pair055 (cat055 (uC057 3 ud vd) (vC057 3 ud vd))
              (T1055 h s (cat055 (uC057 3 u v) (vC057 3 u v))) := by
  rw [(component4_mask_compat060 u v).1, (component4_mask_compat060 u v).2,
    (component4_mask_compat060 ud vd).1, (component4_mask_compat060 ud vd).2]
  exact hCj

end KWBlocks060
