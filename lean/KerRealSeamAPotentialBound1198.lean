import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA7d (1198): the rescaled sector-2 potential is bounded on the unit ball

Port of accepted Written 1172 (kerreal-j10fibre-1172-03076c) §4 (iii), contract unit
`KerRealSeamAPort1186.SA7d_stmt` (src/KerRealSeamAPortContract1186.lean:170 = SA7a → SA7b → SA7c → SA7,
the four Props at :138-169). This module does NOT import the contract; the four Props are restated
below verbatim (same `open` lines as the contract) and matched in the check unit.

Route: from `S2Weight` at `hs.1`, `hs.2.2.1` get `M`; from SA7c get `CG > 0`; put
`K₂ = √12 · (CG/4 + e^M/3)`. For `x = c + (c 2/4) • q`: `x 2 > 3 c 2/4`, `x ∈ spatialH`,
`x ∈ ball908 c (c 2/4)`; accepted S3 `potential_opNorm_le_frobenius_1183` and SA7a give
`‖V2 d x‖ ≤ √(12 A² + 2 g²) ≤ √12 (A + g)` with `A = h|P|`, `g = |∇u|`; SA7b gives `x 2 · A ≤ e^M`,
SA7c gives `g ≤ CG / c 2`.
-/

set_option autoImplicit false

namespace KerRealSeamAPotentialBound1198

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-! ## The contract Props, verbatim from `KerRealSeamAPort1186` (src :138-170) -/

/-- SA7a (contract :140), verbatim. -/
def SA7a_stmt : Prop :=
  ∀ (d : Data) (z : SpatialPoint),
    ∑ bk, ∑ k, (KerRealEvenSixNormalForm1177.potentialMatrix2 d z bk k) ^ 2 =
      12 * (Real.exp (-KWTargetApproximation.U d (insertTime 0 z))) ^ 2 *
          ((KWTargetApproximation.Pr d (insertTime 0 z)) ^ 2 +
            (KWTargetApproximation.Pi d (insertTime 0 z)) ^ 2) +
        2 * ∑ j : Fin 3, (KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)) ^ 2

/-- SA7b (contract :149), verbatim. -/
def SA7b_stmt : Prop :=
  ∀ (d : Data) (M : ℝ),
    WeightBound d.a M (fun z => Real.exp (KWTargetApproximation.U d (insertTime 0 z))) →
    ∀ z ∈ spatialH,
      z 2 * (Real.exp (-KWTargetApproximation.U d (insertTime 0 z)) *
        Real.sqrt ((KWTargetApproximation.Pr d (insertTime 0 z)) ^ 2 +
          (KWTargetApproximation.Pi d (insertTime 0 z)) ^ 2)) ≤ Real.exp M

/-- SA7c (contract :158), verbatim. -/
def SA7c_stmt : Prop :=
  ∀ d : Data, KWMinimumTarget.ScalarData d →
    ∃ CG : ℝ, 0 < CG ∧ ∀ c ∈ spatialH, ∀ z ∈ KerRealLocalSystem974.ball908 c (c 2 / 4),
      Real.sqrt (∑ j : Fin 3,
        (KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)) ^ 2) ≤ CG / c 2

/-- SA7 (contract :164), verbatim. -/
def SA7_stmt : Prop :=
  ∀ d : Data, KWMinimumTarget.ScalarData d → KWSequential713.S2Weight →
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ c : SpatialPoint, 0 < c 2 → ∀ q ∈ KerRealLocalSystem974.ball908 0 1,
      ‖(c 2 / 4) • V2 d (c + (c 2 / 4) • q)‖ ≤ K₂

/-- SA7d (contract :170), verbatim. -/
def SA7d_stmt : Prop := SA7a_stmt → SA7b_stmt → SA7c_stmt → SA7_stmt

/-! ## Rescaled-ball geometry (re-proved; template `rescaled_mem_spatialH_1193`, not on this path) -/

/-- For `q` in the open unit ball and `0 < c 2`: `(c + (c 2/4) • q) 2 > 3 (c 2/4)`, and
`c + (c 2/4) • q ∈ ball908 c (c 2/4)` (squared distance `(c 2/4)² ∑ q_j² < (c 2/4)²`). -/
theorem rescaled_geometry_1198 (c : SpatialPoint) (hc : 0 < c 2) (q : SpatialPoint)
    (hq : q ∈ KerRealLocalSystem974.ball908 0 1) :
    3 * (c 2 / 4) < (c + (c 2 / 4) • q) 2 ∧
      c + (c 2 / 4) • q ∈ KerRealLocalSystem974.ball908 c (c 2 / 4) := by
  have hsum : ∑ j : Fin 3, (q j - (0 : SpatialPoint) j) ^ 2 < (1 : ℝ) ^ 2 := hq.2
  simp only [Pi.zero_apply, sub_zero, one_pow, Fin.sum_univ_three] at hsum
  have hq2 : (q 2) ^ 2 < 1 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hlo : -1 < q 2 := by nlinarith [sq_nonneg (q 2 + 1)]
  have hr : 0 < c 2 / 4 := by positivity
  refine ⟨?_, hr, ?_⟩
  · show 3 * (c 2 / 4) < (c + (c 2 / 4) • q) 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_pos hr (show (0 : ℝ) < q 2 + 1 by linarith)]
  · show ∑ j : Fin 3, ((c + (c 2 / 4) • q) j - c j) ^ 2 < (c 2 / 4) ^ 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Fin.sum_univ_three]
    have hr2 : 0 < (c 2 / 4) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hsum hr2]

/-! ## The real-arithmetic core -/

/-- With `A = h √P`, `g = √G`: `Vn ≤ √(12 h² P + 2 G)`, `y A ≤ E`, `g ≤ CG / s`, `3 (s/4) < y`
give `(s/4) Vn ≤ √12 (CG/4 + E/3)`. -/
theorem scaled_core_1198 (s y h P G Vn E CG : ℝ) (hs : 0 < s) (hy : 3 * (s / 4) < y)
    (hh : 0 ≤ h) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hVn : Vn ≤ Real.sqrt (12 * h ^ 2 * P + 2 * G))
    (hB : y * (h * Real.sqrt P) ≤ E) (hC : Real.sqrt G ≤ CG / s) :
    (s / 4) * Vn ≤ Real.sqrt 12 * (CG / 4 + E / 3) := by
  set A := h * Real.sqrt P with hAdef
  set g := Real.sqrt G with hgdef
  have hA : 0 ≤ A := mul_nonneg hh (Real.sqrt_nonneg P)
  have hg : 0 ≤ g := Real.sqrt_nonneg G
  have hA2 : A ^ 2 = h ^ 2 * P := by rw [hAdef, mul_pow, Real.sq_sqrt hP]
  have hg2 : g ^ 2 = G := Real.sq_sqrt hG
  have hF : 12 * h ^ 2 * P + 2 * G ≤ 12 * (A + g) ^ 2 := by
    nlinarith [mul_nonneg hA hg, sq_nonneg g]
  have hroot : Real.sqrt (12 * h ^ 2 * P + 2 * G) ≤ Real.sqrt 12 * (A + g) := by
    calc Real.sqrt (12 * h ^ 2 * P + 2 * G) ≤ Real.sqrt (12 * (A + g) ^ 2) := Real.sqrt_le_sqrt hF
      _ = Real.sqrt 12 * (A + g) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12), Real.sqrt_sq (add_nonneg hA hg)]
  have hs4 : 0 ≤ s / 4 := by positivity
  have h12 : 0 ≤ Real.sqrt 12 := Real.sqrt_nonneg 12
  have hAE : (s / 4) * A ≤ E / 3 := by
    have : 3 * (s / 4) * A ≤ y * A := mul_le_mul_of_nonneg_right hy.le hA
    linarith
  have hgC : (s / 4) * g ≤ CG / 4 := by
    have : g * s ≤ CG := (le_div_iff₀ hs).mp hC
    linarith
  calc (s / 4) * Vn ≤ (s / 4) * (Real.sqrt 12 * (A + g)) :=
        mul_le_mul_of_nonneg_left (hVn.trans hroot) hs4
    _ = Real.sqrt 12 * ((s / 4) * A + (s / 4) * g) := by ring
    _ ≤ Real.sqrt 12 * (CG / 4 + E / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) h12

/-! ## Pointwise assembly and SA7d -/

/-- At one point `x` of `spatialH` with `x 2 > 3 (c 2/4)` and `x ∈ ball908 c (c 2/4)`. -/
theorem scaled_potential_pointwise_1198 (hA : SA7a_stmt) (hB : SA7b_stmt) (d : Data) (M CG : ℝ)
    (hM : WeightBound d.a M (fun z => Real.exp (KWTargetApproximation.U d (insertTime 0 z))))
    (hG : ∀ c ∈ spatialH, ∀ z ∈ KerRealLocalSystem974.ball908 c (c 2 / 4),
      Real.sqrt (∑ j : Fin 3,
        (KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)) ^ 2) ≤ CG / c 2)
    (c : SpatialPoint) (hc : 0 < c 2) (x : SpatialPoint) (hx2 : 3 * (c 2 / 4) < x 2)
    (hxball : x ∈ KerRealLocalSystem974.ball908 c (c 2 / 4)) :
    ‖(c 2 / 4) • V2 d x‖ ≤ Real.sqrt 12 * (CG / 4 + Real.exp M / 3) := by
  have hxH : x ∈ spatialH := by
    show 0 < x 2
    linarith
  have hcH : c ∈ spatialH := hc
  have hVn := potential_opNorm_le_frobenius_1183 d x
  rw [hA d (zOf x)] at hVn
  have hBx := hB d M hM (zOf x) hxH
  have hCx := hG c hcH (zOf x) hxball
  have hr : (0 : ℝ) < c 2 / 4 := by positivity
  calc ‖(c 2 / 4) • V2 d x‖ ≤ ‖(c 2 / 4 : ℝ)‖ * ‖V2 d x‖ :=
        ContinuousLinearMap.opNorm_smul_le (c 2 / 4 : ℝ) (V2 d x)
    _ = (c 2 / 4) * ‖V2 d x‖ := by rw [Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ Real.sqrt 12 * (CG / 4 + Real.exp M / 3) :=
        scaled_core_1198 (c 2) (zOf x 2) _ _ _ _ _ CG hc hx2 (Real.exp_pos _).le
          (by positivity) (Finset.sum_nonneg (fun j _ => sq_nonneg _)) hVn hBx hCx

/-- **SA7d.** Type is the accepted contract `KerRealSeamAPort1186.SA7d_stmt`
(src/KerRealSeamAPortContract1186.lean:170) verbatim, with `K₂ = √12 · (CG/4 + e^M/3)`. -/
theorem seamA_SA7d_potentialBound1198 : SA7d_stmt := by
  intro hA hB hC d hs hS2W
  obtain ⟨M, hM⟩ := hS2W d hs.1 hs.2.2.1
  obtain ⟨CG, hCG, hG⟩ := hC d hs
  refine ⟨Real.sqrt 12 * (CG / 4 + Real.exp M / 3), by positivity, ?_⟩
  intro c hc q hq
  obtain ⟨hx2, hxball⟩ := rescaled_geometry_1198 c hc q hq
  exact scaled_potential_pointwise_1198 hA hB d M CG hM hG c hc _ hx2 hxball

end KerRealSeamAPotentialBound1198
