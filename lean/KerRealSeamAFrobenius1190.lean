import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA7a (1190): exact Frobenius identity of the literal 24 × 6 sector-2 potential

Target: the accepted contract unit `KerRealSeamAPort1186.SA7a_stmt`
(work/parallel-kw/kerreal-seamaport-1186-0c3dee/src/KerRealSeamAPortContract1186.lean:138-144),
restated verbatim below; this module does NOT import the contract (the check unit matches it).
Port source: accepted Written 1172 (B.1). Objects: accepted 1177 `potentialMatrix2`, `potentialRows2`
and 1174 `outputTableEven6` (definitions only, on the r2bseam-1183 path).

Proof split:
* `outputTableEven6_sq_sum1190`: the 12 rows sit in 12 distinct slots of the 8 × 3 table, the other 12 slots are 0.
* `potentialSlots_sq_sum1190`: the same, column by column, for a 12 × 6 row array.
* `potentialRows_frobenius_abstract1190`: the row sum of squares for the literal rows at abstract reals
  `s h p q g` with `s ^ 2 = 1 / 2`.
* `seamA_SA7a_frobenius1190`: the unit, with `s = (√2)⁻¹`, `h = exp (-U)`, `p = Pr`, `q = Pi`, `g = gradient`.
-/

set_option autoImplicit false

namespace KerRealSeamAFrobenius1190

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-- Placement: `outputTableEven6` puts the 12 entries of `r` in 12 distinct slots and 0 elsewhere. -/
theorem outputTableEven6_sq_sum1190 (r : Fin 12 → ℝ) :
    ∑ b : Fin 8, ∑ c : Fin 3, (KerRealEvenSixRawRows1174.outputTableEven6 r b c) ^ 2 =
      r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2 + r 6 ^ 2 + r 7 ^ 2 + r 8 ^ 2 +
        r 9 ^ 2 + r 10 ^ 2 + r 11 ^ 2 := by
  simp only [KerRealEvenSixRawRows1174.outputTableEven6, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp (config := {decide := true})
  ring

/-- Placement column by column, for a 12 × 6 row array. -/
theorem potentialSlots_sq_sum1190 (R : Fin 12 → Fin 6 → ℝ) :
    ∑ bk : Fin 8 × Fin 3, ∑ k : Fin 6,
        (KerRealEvenSixRawRows1174.outputTableEven6 (fun r => R r k) bk.1 bk.2) ^ 2 =
      ∑ k : Fin 6, (R 0 k ^ 2 + R 1 k ^ 2 + R 2 k ^ 2 + R 3 k ^ 2 + R 4 k ^ 2 + R 5 k ^ 2 + R 6 k ^ 2 +
        R 7 k ^ 2 + R 8 k ^ 2 + R 9 k ^ 2 + R 10 k ^ 2 + R 11 k ^ 2) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Fintype.sum_prod_type]
  exact outputTableEven6_sq_sum1190 (fun r => R r k)

/-- The literal rows of 1177 `potentialRows2` (src :76-93) at abstract reals, with `s ^ 2 = 1 / 2`. -/
theorem potentialRows_frobenius_abstract1190 (s h p q : ℝ) (g : Fin 3 → ℝ) (hs : s ^ 2 = 1 / 2)
    (R : Fin 12 → Fin 6 → ℝ)
    (hR : R = ![![0, 0, 0, 0, -(2 * s * h * q), 2 * s * h * p], ![0, 0, h * p, h * q, 0, s * g 2],
      ![0, 0, h * q, -(h * p), -(s * g 2), 0], ![0, 0, -(h * q), h * p, s * g 2, 0], ![0, 0, h * p, h * q, 0, s * g 2],
      ![-(h * p), h * q, 0, 0, -(s * g 1), -(s * g 0)], ![-(h * q), -(h * p), 0, 0, s * g 0, -(s * g 1)],
      ![-(h * q), -(h * p), 0, 0, s * g 0, -(s * g 1)], ![h * p, -(h * q), 0, 0, s * g 1, s * g 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -(2 * s * h * p), -(2 * s * h * q)]]) :
    ∑ k : Fin 6, (R 0 k ^ 2 + R 1 k ^ 2 + R 2 k ^ 2 + R 3 k ^ 2 + R 4 k ^ 2 + R 5 k ^ 2 + R 6 k ^ 2 +
        R 7 k ^ 2 + R 8 k ^ 2 + R 9 k ^ 2 + R 10 k ^ 2 + R 11 k ^ 2) =
      12 * h ^ 2 * (p ^ 2 + q ^ 2) + 2 * ∑ j : Fin 3, g j ^ 2 := by
  subst hR
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  linear_combination (8 * h ^ 2 * (p ^ 2 + q ^ 2) + 4 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2)) * hs

/-- SA7a: `‖V₂‖_F² = 12 h² (Pr² + Pi²) + 2 |∇u|²` for the literal 24 × 6 potential (1172 (B.1));
the type is the contract's `SA7a_stmt` body verbatim. -/
theorem seamA_SA7a_frobenius1190 :
    ∀ (d : Data) (z : SpatialPoint),
    ∑ bk, ∑ k, (KerRealEvenSixNormalForm1177.potentialMatrix2 d z bk k) ^ 2 =
      12 * (Real.exp (-KWTargetApproximation.U d (insertTime 0 z))) ^ 2 *
          ((KWTargetApproximation.Pr d (insertTime 0 z)) ^ 2 +
            (KWTargetApproximation.Pi d (insertTime 0 z)) ^ 2) +
        2 * ∑ j : Fin 3, (KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)) ^ 2 := by
  intro d z
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (potentialSlots_sq_sum1190 (KerRealEvenSixNormalForm1177.potentialRows2 d z)).trans
    (potentialRows_frobenius_abstract1190 (Real.sqrt 2)⁻¹ (Real.exp (-KWTargetApproximation.U d (insertTime 0 z)))
      (KWTargetApproximation.Pr d (insertTime 0 z)) (KWTargetApproximation.Pi d (insertTime 0 z))
      (fun j => KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)) hs
      (KerRealEvenSixNormalForm1177.potentialRows2 d z) rfl)

end KerRealSeamAFrobenius1190
