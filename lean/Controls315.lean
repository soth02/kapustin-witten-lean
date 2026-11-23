import H2Model315

/-!
# Controls for energy-stepc3-h2-model-lean-315

(C1) genericity probe for (b): the A_E identity is not closed by `rfl` (checked with `fail_if_success`), while
`Hpt_eq_slotOp` is (definitional row, labelled so); and the multiplier is not identically zero (the C2 witness has
`‖M w‖^2 = 96`), so (b) is not `0 = 0`.
(C2) `C_alg = 1` mutant: `¬ CalgBound 1`, failing at the explicit fiber field `A = (e0, e1, e2, 0)`, `P = 0`,
`w = (a, b)` below: `‖M(A,0) w‖ = √96 > √3 · √24 = |A| |w|`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.Controls

open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3StaticSlices KWEnergyStepC3H2Model315

/-- (C1) the identity (b) is not definitional: `rfl` fails, the proved lemma closes it. -/
example (d : KWTargetApproximation.Data) (v : SliceCorrection) (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z - H2 v z = multL (dA d z) (dP d z) (v.1 z, v.2 z) := by
  fail_if_success rfl
  exact Hpt_sub_H2 d v z

/-- (C1) the slot-map row is definitional (labelled so). -/
example (d : KWTargetApproximation.Data) :
    KWE3HExt146.Hpt d = slotOp (sliceBg (KWTargetApproximation.U d) (KWTargetApproximation.Pr d)
      (KWTargetApproximation.Pi d)) := rfl

/-- Witness background `A = (e0, e1, e2, 0)`. -/
def Aw : Fields := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
def aw : Fields := ![![1, 0, 1], ![0, 1, 0], ![-1, 0, 1], ![1, 1, 0]]
def bw : Fields := ![![2, 0, 1], ![0, 2, -1], ![-1, 1, 2], ![0, 1, 0]]

/-! Row-order anchor (L-646b64ef2535): one fixture entry per pinned row `orderedRows ... k` at the witness. -/

theorem row0_w : orderedRows Aw 0 aw bw 0 0 0 = ![-2, 0, 2] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem row1_w : orderedRows Aw 0 aw bw 0 0 1 = ![0, -2, 0] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem row2_w : orderedRows Aw 0 aw bw 0 0 2 = ![4, 0, 2] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem row3_w : orderedRows Aw 0 aw bw 0 0 3 = ![2, 0, 2] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem row4_w : orderedRows Aw 0 aw bw 0 0 4 = ![0, 4, -2] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem row5_w : orderedRows Aw 0 aw bw 0 0 5 = ![-2, 2, 4] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem row6_w : orderedRows Aw 0 aw bw 0 0 6 = ![2, 2, 0] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem row7_w : orderedRows Aw 0 aw bw 0 0 7 = ![0, -2, 0] := by
  funext m; fin_cases m <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Aw, aw, bw] <;> norm_num

theorem orderedRows_w : orderedRows Aw 0 aw bw 0 0 =
    ![![-2, 0, 2], ![0, -2, 0], ![4, 0, 2], ![2, 0, 2], ![0, 4, -2], ![-2, 2, 4], ![2, 2, 0], ![0, -2, 0]] := by
  funext k; fin_cases k
  exacts [row0_w, row1_w, row2_w, row3_w, row4_w, row5_w, row6_w, row7_w]

theorem rows_w : KWA3StaticTimeSplit.normalize (orderedRows Aw 0 aw bw 0 0) =
    ![![0, -2, 0], ![-2, 0, 2], ![0, -2, 0], ![4, 0, 2], ![-2, -2, 0], ![-2, 2, 4], ![0, -4, 2], ![2, 0, 2]] := by
  rw [orderedRows_w]
  funext k m; fin_cases k <;> fin_cases m <;> simp [KWA3StaticTimeSplit.normalize]

theorem norm_mult_w : ‖mult Aw 0 (aw, bw)‖ = Real.sqrt 96 := by
  rw [mult, EuclideanSpace.norm_eq]
  congr 1
  simp only [rows_w, KWA3OutputL2.pack, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp
  norm_num

theorem fnorm_Aw : fnorm Aw = Real.sqrt 3 := by
  rw [fnorm]; congr 1; simp [Aw, Fin.sum_univ_succ]; norm_num

theorem fnorm_zero : fnorm 0 = 0 := by
  simp [fnorm]

theorem wnorm_w : wnorm (aw, bw) = Real.sqrt 24 := by
  rw [wnorm]; congr 1; simp [aw, bw, Fin.sum_univ_succ]; norm_num

/-- **(C2) the `C_alg = 1` mutant fails** at the explicit field `(Aw, 0; aw, bw)`. -/
theorem not_CalgBound_one : ¬ CalgBound 1 := by
  intro h
  have h1 := h Aw 0 (aw, bw)
  rw [norm_mult_w, fnorm_Aw, fnorm_zero, wnorm_w, add_zero, one_mul, ← Real.sqrt_mul (by norm_num)] at h1
  have h2 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 * 24) (by norm_num : (3 * 24 : ℝ) < 96)
  linarith

/-- Non-degeneracy of (b): the multiplier is not identically zero. -/
theorem mult_ne_zero_w : mult Aw 0 (aw, bw) ≠ 0 := by
  intro h
  have := norm_mult_w
  rw [h, norm_zero] at this
  have h2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 96)
  linarith

end KWEnergyStepC3H2Model315.Controls
