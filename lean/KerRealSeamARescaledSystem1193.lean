import KerRealSeamARescale1190
import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA8 (1193): the rescaled sector-2 system on the unit ball

Port of accepted Written 1172 (kerreal-j10fibre-1172-03076c) seam (a), contract unit
`KerRealSeamAPort1186.SA8_stmt` (src/KerRealSeamAPortContract1186.lean:173-177). This module does NOT
import the contract. Route: the height bound puts `c + (c 2 / 4) • q` in `spatialH` for `q` in the
open unit ball; the accepted unconditional S2 iff `hpt_zero_iff_principalA_1183` turns the kernel
equation there into the R1 system; the accepted SA4 identity `seamA_SA4_rescale1190` at
`r = c 2 / 4` factors `r` out of the rescaled `principalA`. No smoothness hypothesis on `f`.
-/

set_option autoImplicit false

namespace KerRealSeamARescaledSystem1193

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-- Height bound (shape of the off-path 999 `quarter_pos999`, proved directly from the `ball908`
and `spatialH` bodies): for `q` in the open unit ball, `(c + (c 2 / 4) • q) 2 > 3 c 2 / 4 > 0`. -/
theorem rescaled_mem_spatialH_1193 (c : SpatialPoint) (hc : 0 < c 2) (q : SpatialPoint)
    (hq : q ∈ KerRealLocalSystem974.ball908 0 1) :
    c + (c 2 / 4) • q ∈ spatialH := by
  have hsum : ∑ j : Fin 3, (q j - (0 : SpatialPoint) j) ^ 2 < (1 : ℝ) ^ 2 := hq.2
  simp only [Pi.zero_apply, sub_zero, one_pow, Fin.sum_univ_three] at hsum
  have hq2 : (q 2) ^ 2 < 1 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hlo : -1 < q 2 := by nlinarith [sq_nonneg (q 2 + 1)]
  have hprod : 0 < c 2 * (q 2 + 1) := mul_pos hc (by linarith)
  show 0 < (c + (c 2 / 4) • q) 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

/-- **SA8.** The rescaled sector-2 system on the unit ball; type is the accepted contract
`KerRealSeamAPort1186.SA8_stmt` (src/KerRealSeamAPortContract1186.lean:173-177) verbatim. -/
theorem seamA_SA8_rescaledSystem1193 :
    ∀ (d : Data) (f : Field), (∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0) →
      ∀ c : SpatialPoint, 0 < c 2 → ∀ q ∈ KerRealLocalSystem974.ball908 0 1,
        KerRealAbstractCliffordDerivative1178.principalA alpha2 (fun p => F2 f (c + (c 2 / 4) • p)) q +
          ((c 2 / 4) • V2 d (c + (c 2 / 4) • q)) (F2 f (c + (c 2 / 4) • q)) = 0 := by
  intro d f hker c hc q hq
  have hx : c + (c 2 / 4) • q ∈ spatialH := rescaled_mem_spatialH_1193 c hc q hq
  have hS2 := (hpt_zero_iff_principalA_1183 d f (c + (c 2 / 4) • q)).mp (hker _ hx)
  rw [KerRealSeamARescale1190.seamA_SA4_rescale1190 alpha2 (F2 f) c (c 2 / 4) q,
    ContinuousLinearMap.smul_apply, ← smul_add, hS2, smul_zero]

end KerRealSeamARescaledSystem1193
