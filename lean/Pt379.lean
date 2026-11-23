import Rows361

/-!
# Job energy-stepc3-seamsmall-lean-379 (ENERGY-STEPC3-SEAMSMALL-Lean): pointwise half

The jet-free rows `orderedRows A P a b 0 0` are bilinear in the background pair `(A, P)` and the value pair
`(a, b)`.  `rowsCLM` is that bilinear map (packed), `Calg0 := ‖rowsCLM‖` its operator norm (sup norms on the
Pi/product carriers, Euclidean norm on `OutputValue`).  `PtDiff` is the pointwise background-difference bound
on `knotBall`: `‖(dA z, dPhi z)‖ * y ≤ om`.  `seamDiff_pt` composes the two at one point.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3SeamSmall379

open MeasureTheory KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWEnergyStepC3S10Lean298 KWEnergyStepC3AK083N361

/-- Jet-free rows as a function of (background pair, value pair). -/
def rowsV (x y : Fields × Fields) : KWA3OutputL2.OutputValue :=
  KWA3OutputL2.pack (orderedRows x.1 x.2 y.1 y.2 0 0)

theorem bracket_add_left (a a' b : Vec) : bracket (a + a') b = bracket a b + bracket a' b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem bracket_add_right (a b b' : Vec) : bracket a (b + b') = bracket a b + bracket a b' := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem bracket_smul_left (c : ℝ) (a b : Vec) : bracket (c • a) b = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem bracket_smul_right (c : ℝ) (a b : Vec) : bracket a (c • b) = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem hodge_add (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun k l => B k l + B' k l) i j = hodge B i j + hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel

theorem hodge_smul (c : ℝ) (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun k l => c • B k l) i j = c • hodge B i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge]

section rowlin
variable (A P a b a' b' : Fields) (c : ℝ) (i j : Fin 4)

theorem linearC_add_r : linearC A P (a + a') (b + b') 0 i j = linearC A P a b 0 i j + linearC A P a' b' 0 i j := by
  simp only [linearC, cov, Pi.add_apply, Pi.zero_apply, bracket_add_left, bracket_add_right]; abel
theorem linearB_add_r : linearB A P (a + a') (b + b') 0 i j = linearB A P a b 0 i j + linearB A P a' b' 0 i j := by
  simp only [linearB, cov, Pi.add_apply, Pi.zero_apply, bracket_add_left, bracket_add_right]; abel
theorem linearG_add_r : linearG A P (a + a') (b + b') 0 = linearG A P a b 0 + linearG A P a' b' 0 := by
  simp only [linearG, cov, Pi.add_apply, Pi.zero_apply, bracket_add_left, bracket_add_right]; abel
theorem gaugeS_add_r : gaugeS A P (a + a') (b + b') 0 = gaugeS A P a b 0 + gaugeS A P a' b' 0 := by
  simp only [gaugeS, cov, Pi.add_apply, Pi.zero_apply, bracket_add_left, bracket_add_right]; abel
theorem linearC_smul_r : linearC A P (c • a) (c • b) 0 i j = c • linearC A P a b 0 i j := by
  simp only [linearC, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_sub, smul_zero]
theorem linearB_smul_r : linearB A P (c • a) (c • b) 0 i j = c • linearB A P a b 0 i j := by
  simp only [linearB, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_sub, smul_zero]
theorem linearG_smul_r : linearG A P (c • a) (c • b) 0 = c • linearG A P a b 0 := by
  simp only [linearG, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_neg, smul_zero]
theorem gaugeS_smul_r : gaugeS A P (c • a) (c • b) 0 = c • gaugeS A P a b 0 := by
  simp only [gaugeS, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_zero]
theorem linearC_smul_l : linearC (c • A) (c • P) a b 0 i j = c • linearC A P a b 0 i j := by
  simp only [linearC, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_sub, smul_zero]
theorem linearB_smul_l : linearB (c • A) (c • P) a b 0 i j = c • linearB A P a b 0 i j := by
  simp only [linearB, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_sub, smul_zero]
theorem linearG_smul_l : linearG (c • A) (c • P) a b 0 = c • linearG A P a b 0 := by
  simp only [linearG, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_neg, smul_zero]
theorem gaugeS_smul_l : gaugeS (c • A) (c • P) a b 0 = c • gaugeS A P a b 0 := by
  simp only [gaugeS, cov, Pi.smul_apply, Pi.zero_apply, bracket_smul_left, bracket_smul_right,
    smul_add, smul_zero]

theorem linearQ_add_r : linearQ A P (a + a') (b + b') 0 0 i j = linearQ A P a b 0 0 i j + linearQ A P a' b' 0 0 i j := by
  have hB : linearB A P (a + a') (b + b') 0 = fun k l => linearB A P a b 0 k l + linearB A P a' b' 0 k l := by
    funext k l; exact linearB_add_r A P a b a' b' k l
  rw [linearQ, linearQ, linearQ, hB, hodge_add, linearC_add_r]; abel
theorem linearQ_smul_r : linearQ A P (c • a) (c • b) 0 0 i j = c • linearQ A P a b 0 0 i j := by
  have hB : linearB A P (c • a) (c • b) 0 = fun k l => c • linearB A P a b 0 k l := by
    funext k l; exact linearB_smul_r A P a b c k l
  rw [linearQ, linearQ, hB, hodge_smul, linearC_smul_r, smul_add]
theorem linearQ_smul_l : linearQ (c • A) (c • P) a b 0 0 i j = c • linearQ A P a b 0 0 i j := by
  have hB : linearB (c • A) (c • P) a b 0 = fun k l => c • linearB A P a b 0 k l := by
    funext k l; exact linearB_smul_l A P a b c k l
  rw [linearQ, linearQ, hB, hodge_smul, linearC_smul_l, smul_add]
end rowlin

theorem rows_add_left (A P A' P' a b : Fields) :
    orderedRows (A + A') (P + P') a b 0 0 = orderedRows A P a b 0 0 + orderedRows A' P' a b 0 0 := by
  have h := orderedRows_bg_sub (A + A') (P + P') A' P' a b
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  rw [← h, sub_add_cancel]

theorem rows_add_right (A P a b a' b' : Fields) :
    orderedRows A P (a + a') (b + b') 0 0 = orderedRows A P a b 0 0 + orderedRows A P a' b' 0 0 := by
  funext ρ
  fin_cases ρ
  · exact linearQ_add_r A P a b a' b' 0 1
  · exact linearQ_add_r A P a b a' b' 0 2
  · exact linearQ_add_r A P a b a' b' 0 3
  · exact linearQ_add_r A P a b a' b' 1 2
  · exact linearQ_add_r A P a b a' b' 1 3
  · exact linearQ_add_r A P a b a' b' 2 3
  · exact linearG_add_r A P a b a' b'
  · exact gaugeS_add_r A P a b a' b'

theorem rows_smul_left (c : ℝ) (A P a b : Fields) :
    orderedRows (c • A) (c • P) a b 0 0 = c • orderedRows A P a b 0 0 := by
  funext ρ
  fin_cases ρ
  · exact linearQ_smul_l A P a b c 0 1
  · exact linearQ_smul_l A P a b c 0 2
  · exact linearQ_smul_l A P a b c 0 3
  · exact linearQ_smul_l A P a b c 1 2
  · exact linearQ_smul_l A P a b c 1 3
  · exact linearQ_smul_l A P a b c 2 3
  · exact linearG_smul_l A P a b c
  · exact gaugeS_smul_l A P a b c

theorem rows_smul_right (c : ℝ) (A P a b : Fields) :
    orderedRows A P (c • a) (c • b) 0 0 = c • orderedRows A P a b 0 0 := by
  funext ρ
  fin_cases ρ
  · exact linearQ_smul_r A P a b c 0 1
  · exact linearQ_smul_r A P a b c 0 2
  · exact linearQ_smul_r A P a b c 0 3
  · exact linearQ_smul_r A P a b c 1 2
  · exact linearQ_smul_r A P a b c 1 3
  · exact linearQ_smul_r A P a b c 2 3
  · exact linearG_smul_r A P a b c
  · exact gaugeS_smul_r A P a b c

/-- The bilinear row map (algebraic). -/
def rowsBil : (Fields × Fields) →ₗ[ℝ] (Fields × Fields) →ₗ[ℝ] KWA3OutputL2.OutputValue :=
  LinearMap.mk₂ ℝ rowsV
    (fun x x' y => by
      (simp only [rowsV, Prod.fst_add, Prod.snd_add, rows_add_left]) <;>
      exact (KWA3OutputL2.packMap.map_add _ _))
    (fun c x y => by
      (simp only [rowsV, Prod.smul_fst, Prod.smul_snd, rows_smul_left]) <;>
      exact (KWA3OutputL2.packMap.map_smul c _))
    (fun x y y' => by
      (simp only [rowsV, Prod.fst_add, Prod.snd_add, rows_add_right]) <;>
      exact (KWA3OutputL2.packMap.map_add _ _))
    (fun c x y => by
      (simp only [rowsV, Prod.smul_fst, Prod.smul_snd, rows_smul_right]) <;>
      exact (KWA3OutputL2.packMap.map_smul c _))

/-- The bilinear row map, continuous (finite dimensions). -/
def rowsCLM : (Fields × Fields) →L[ℝ] (Fields × Fields) →L[ℝ] KWA3OutputL2.OutputValue :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Fields × Fields) →ₗ[ℝ] KWA3OutputL2.OutputValue) ≃ₗ[ℝ]
      ((Fields × Fields) →L[ℝ] KWA3OutputL2.OutputValue)).toLinearMap ∘ₗ rowsBil)

theorem rowsCLM_apply (x y : Fields × Fields) : rowsCLM x y = rowsV x y := by
  rfl

/-- The algebraic constant `C_alg` (operator norm of the jet-free row map). -/
def Calg0 : ℝ := ‖rowsCLM‖

theorem Calg0_nonneg : 0 ≤ Calg0 := by unfold Calg0; exact norm_nonneg rowsCLM

/-- **Card (b), PtDiff**: pointwise bound on the background difference on the knot ball (sup norm, `y = z 2`). -/
def PtDiff (d : KWTargetApproximation.Data) (j : Fin 2) (dp om : ℝ) : Prop :=
  ∀ z ∈ knotBall d j dp, 0 < z 2 →
    ‖((dA d (KWTargetApproximation.center d j) z, dPhi d (KWTargetApproximation.center d j) z) : Fields × Fields)‖
      * z 2 ≤ om

/-- `seamDiff` has the norm of the bilinear row map at (background difference, values). -/
theorem norm_seamDiff (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    ‖seamDiff d p v z‖ = ‖rowsCLM (dA d p z, dPhi d p z) (KWA3SliceCore.sliceValue v z)‖ := by
  rw [seamDiff, KWA3StaticTimeSplit.normalize_pack_norm, rowsCLM_apply]
  rfl

/-- Bracket (bilinearity) bound. -/
theorem norm_seamDiff_le (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    ‖seamDiff d p v z‖ ≤ Calg0 * ‖((dA d p z, dPhi d p z) : Fields × Fields)‖ * ‖KWA3SliceCore.sliceValue v z‖ := by
  rw [norm_seamDiff]; exact rowsCLM.le_opNorm₂ _ _

/-- Each value entry is bounded by `y * sqrt(yDensity)`. -/
theorem entry_le (v : SliceCorrection) (z : SpatialPoint) (hz : 0 < z 2) (i : Fin 4) (k : Fin 3) :
    |v.1 z i k| ≤ z 2 * Real.sqrt (yDensity v z) ∧ |v.2 z i k| ≤ z 2 * Real.sqrt (yDensity v z) := by
  have hterm : (v.1 z i k / z 2) ^ 2 + (v.2 z i k / z 2) ^ 2 ≤ yDensity v z := by
    unfold yDensity
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 4 => ∑ k : Fin 3,
      ((v.1 z i k / z 2) ^ 2 + (v.2 z i k / z 2) ^ 2)) (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun k : Fin 3 => (v.1 z i k / z 2) ^ 2 + (v.2 z i k / z 2) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have h1 : |v.1 z i k / z 2| ≤ Real.sqrt (yDensity v z) :=
    Real.abs_le_sqrt (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hterm)
  have h2 : |v.2 z i k / z 2| ≤ Real.sqrt (yDensity v z) :=
    Real.abs_le_sqrt (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hterm)
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem norm_value_le (v : SliceCorrection) (z : SpatialPoint) (hz : 0 < z 2) :
    ‖KWA3SliceCore.sliceValue v z‖ ≤ z 2 * Real.sqrt (yDensity v z) := by
  have h0 : 0 ≤ z 2 * Real.sqrt (yDensity v z) := mul_nonneg hz.le (Real.sqrt_nonneg _)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;>
    refine (pi_norm_le_iff_of_nonneg h0).2 (fun i => (pi_norm_le_iff_of_nonneg h0).2 (fun k => ?_))
  · rw [Real.norm_eq_abs]; exact (entry_le v z hz i k).1
  · rw [Real.norm_eq_abs]; exact (entry_le v z hz i k).2

/-- **First test**: the pointwise composition of `PtDiff` with the bracket bound at one point of `knotBall`. -/
theorem seamDiff_pt (d : KWTargetApproximation.Data) (j : Fin 2) (dp om : ℝ) (h : PtDiff d j dp om)
    (v : SliceCorrection) (z : SpatialPoint) (hzK : z ∈ knotBall d j dp) (hz : 0 < z 2) :
    ‖seamDiff d (KWTargetApproximation.center d j) v z‖ ≤ Calg0 * om * Real.sqrt (yDensity v z) := by
  have hb := h z hzK hz
  have hv := norm_value_le v z hz
  have hs := norm_seamDiff_le d (KWTargetApproximation.center d j) v z
  set B := ‖((dA d (KWTargetApproximation.center d j) z, dPhi d (KWTargetApproximation.center d j) z) :
    Fields × Fields)‖
  have hB : 0 ≤ B := norm_nonneg _
  calc ‖seamDiff d (KWTargetApproximation.center d j) v z‖
      ≤ Calg0 * B * ‖KWA3SliceCore.sliceValue v z‖ := hs
    _ ≤ Calg0 * B * (z 2 * Real.sqrt (yDensity v z)) :=
        mul_le_mul_of_nonneg_left hv (mul_nonneg Calg0_nonneg hB)
    _ = Calg0 * (B * z 2) * Real.sqrt (yDensity v z) := by ring
    _ ≤ Calg0 * om * Real.sqrt (yDensity v z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb Calg0_nonneg) (Real.sqrt_nonneg _)

end KWEnergyStepC3SeamSmall379
