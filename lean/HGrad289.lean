import Sat266
import Frame281

/-! Job kernel-root-taildecay-hgrad-lean-289. Unequal-connection expansion of `W` (Gap254.lean:33).
At every point, `W d v p` is a fixed bilinear map `Bc` applied to the background difference
`x = (dG, dS, dT)` (gradient difference of `U d` against `u₂`, and the two Higgs amplitude
differences `e^{-U} Pr - e^{-u₂} Pr2`, `e^{-U} Pi - e^{-u₂} Pi2`) and to the correction fibre.
`HGRAD d` is the named Prop bounding `y‖dG‖`, `y|dS|`, `y|dT|` by `K (R₀/r + a²/r²)` on
`y > 0`, `r ≥ R₀`; it gives `TailDecay d` (Gap254.lean:39-43) with constant `‖Bc‖ K`.
`ScalarEnd d` (Adapter247) and `FRAME281 d` (Frame281) are carried as binders only. -/

set_option autoImplicit false

noncomputable section

namespace KWRootTailDecayHGrad289
open KWTargetApproximation KWRootL1fGap254 KWRootWTyping259 KWRootTailDecaySat266
open KWOperatorConjugation KWStaticKWAlgebra

/-- Gradient difference `∇U d - ∇u₂` at `p`. -/
noncomputable def dG (d : Data) (p : KWTargetPerturbation.Point) : Vec :=
  fun j => KWStaticKWReconstruction.gradient (U d) j p - KWStaticKWReconstruction.gradient u2pt j p

/-- Higgs amplitude difference `e^{-U} Pr - e^{-u₂} Pr2` at `p`. -/
noncomputable def dS (d : Data) (p : KWTargetPerturbation.Point) : ℝ :=
  Real.exp (-U d p) * KWTargetApproximation.Pr d p - Real.exp (-u2pt p) * Pr2 p

/-- Higgs amplitude difference `e^{-U} Pi - e^{-u₂} Pi2` at `p`. -/
noncomputable def dT (d : Data) (p : KWTargetPerturbation.Point) : ℝ :=
  Real.exp (-U d p) * KWTargetApproximation.Pi d p - Real.exp (-u2pt p) * Pi2 p

/-- The named gradient/Higgs-difference Prop (card statement, amplitude form). -/
noncomputable def HGRAD (d : Data) : Prop :=
  ∃ K R₀ : ℝ, 4 * d.a ≤ R₀ ∧ ∀ p : KWTargetPerturbation.Point,
    0 < p 3 → R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) →
      p 3 * ‖dG d p‖ ≤ K * (R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3)
          + d.a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) ∧
      p 3 * |dS d p| ≤ K * (R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3)
          + d.a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) ∧
      p 3 * |dT d p| ≤ K * (R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3)
          + d.a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2)

/-! Background difference with unequal connections (generalises `rows_Q`, Sat266.lean:86). -/
theorem C_D (A P A' P' a b : Fields) (da : Jets) (i j : Fin 4) :
    linearC A P a b da i j - linearC A' P' a b da i j = linearC (A - A') (P - P') a b 0 i j := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem B_D (A P A' P' a b : Fields) (db : Jets) :
    linearB A P a b db - linearB A' P' a b db = linearB (A - A') (P - P') a b 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_D (A P A' P' a b : Fields) (da db : Jets) (i j : Fin 4) :
    linearQ A P a b da db i j - linearQ A' P' a b da db i j = linearQ (A - A') (P - P') a b 0 0 i j := by
  simp only [linearQ]
  rw [add_sub_add_comm, C_D, hodge_sub_apply, B_D]
theorem G_D (A P A' P' a b : Fields) (db : Jets) :
    linearG A P a b db - linearG A' P' a b db = linearG (A - A') (P - P') a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_D (A P A' P' a b : Fields) (da : Jets) :
    gaugeS A P a b da - gaugeS A' P' a b da = gaugeS (A - A') (P - P') a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem rows_D (A P A' P' a b : Fields) (da db : Jets) :
    rows A P a b da db - rows A' P' a b da db = rows (A - A') (P - P') a b 0 0 := by
  simp only [rows, Matrix.cons_sub_cons, Matrix.empty_sub_empty, Q_D, G_D, S_D]

/-! Homogeneity in the background (general connection). -/
theorem B_S2 (c : ℝ) (A P a b : Fields) : linearB (c • A) (c • P) a b 0 = c • linearB A P a b 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_S2 (c : ℝ) (A P a b : Fields) (i j : Fin 4) :
    linearQ (c • A) (c • P) a b 0 0 i j = c • linearQ A P a b 0 0 i j := by
  simp only [linearQ]; rw [B_S2, hodge_smul_apply, smul_add]; congr 1; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem G_S2 (c : ℝ) (A P a b : Fields) : linearG (c • A) (c • P) a b 0 = c • linearG A P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_S2 (c : ℝ) (A P a b : Fields) : gaugeS (c • A) (c • P) a b 0 = c • gaugeS A P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem rows_S2 (c : ℝ) (A P a b : Fields) : rows (c • A) (c • P) a b 0 0 = c • rows A P a b 0 0 := by
  simp only [rows, Matrix.smul_cons, Matrix.smul_empty, Q_S2, G_S2, S_S2]

/-! Additivity and homogeneity in the correction fibre (general connection, zero jets). -/
theorem B_A2 (A P a b a' b' : Fields) :
    linearB A P (a + a') (b + b') 0 = linearB A P a b 0 + linearB A P a' b' 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_A2 (A P a b a' b' : Fields) (i j : Fin 4) :
    linearQ A P (a + a') (b + b') 0 0 i j = linearQ A P a b 0 0 i j + linearQ A P a' b' 0 0 i j := by
  simp only [linearQ]; rw [B_A2, hodge_add_apply]; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem G_A2 (A P a b a' b' : Fields) :
    linearG A P (a + a') (b + b') 0 = linearG A P a b 0 + linearG A P a' b' 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_A2 (A P a b a' b' : Fields) :
    gaugeS A P (a + a') (b + b') 0 = gaugeS A P a b 0 + gaugeS A P a' b' 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem B_M2 (c : ℝ) (A P a b : Fields) : linearB A P (c • a) (c • b) 0 = c • linearB A P a b 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_M2 (c : ℝ) (A P a b : Fields) (i j : Fin 4) :
    linearQ A P (c • a) (c • b) 0 0 i j = c • linearQ A P a b 0 0 i j := by
  simp only [linearQ]; rw [B_M2, hodge_smul_apply, smul_add]; congr 1; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem G_M2 (c : ℝ) (A P a b : Fields) : linearG A P (c • a) (c • b) 0 = c • linearG A P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_M2 (c : ℝ) (A P a b : Fields) : gaugeS A P (c • a) (c • b) 0 = c • gaugeS A P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem rows_A2 (A P a b a' b' : Fields) :
    rows A P (a + a') (b + b') 0 0 = rows A P a b 0 0 + rows A P a' b' 0 0 := by
  simp only [rows, Matrix.cons_add_cons, Matrix.empty_add_empty, Q_A2, G_A2, S_A2]
theorem rows_M2 (c : ℝ) (A P a b : Fields) :
    rows A P (c • a) (c • b) 0 0 = c • rows A P a b 0 0 := by
  simp only [rows, Matrix.smul_cons, Matrix.smul_empty, Q_M2, G_M2, S_M2]

/-! The background-difference embedding `x ↦ (staticA x.1, staticPhi 1 x.2.1 x.2.2 x.1)`. -/
theorem staticA_add (g g' : Vec) : staticA (g + g') = staticA g + staticA g' := by
  funext i k; fin_cases i <;> fin_cases k <;> simp [staticA] <;> ring
theorem staticA_smul (c : ℝ) (g : Vec) : staticA (c • g) = c • staticA g := by
  funext i k; fin_cases i <;> fin_cases k <;> simp [staticA]
theorem staticA_sub (g g' : Vec) : staticA g - staticA g' = staticA (g - g') := by
  funext i k; fin_cases i <;> fin_cases k <;> simp [staticA]; ring
theorem staticPhi_add (s t s' t' : ℝ) (g g' : Vec) :
    staticPhi 1 (s + s') (t + t') (g + g') = staticPhi 1 s t g + staticPhi 1 s' t' g' := by
  funext i k; fin_cases i <;> fin_cases k <;> simp [staticPhi] <;> ring
theorem staticPhi_smul (c s t : ℝ) (g : Vec) :
    staticPhi 1 (c * s) (c * t) (c • g) = c • staticPhi 1 s t g := by
  funext i k; fin_cases i <;> fin_cases k <;> simp [staticPhi]
theorem staticPhi_sub2 (h pr pi h' pr' pi' : ℝ) (g g' : Vec) :
    staticPhi h pr pi g - staticPhi h' pr' pi' g' = staticPhi 1 (h * pr - h' * pr') (h * pi - h' * pi') (g - g') := by
  funext i k; fin_cases i <;> fin_cases k <;> simp [staticPhi] <;> ring

/-- The bilinear expansion map, uncurried. -/
noncomputable def Bf (x : Vec × ℝ × ℝ) (y : Fields × Fields) : KWAlignedAugmentedSource.Value :=
  rows (staticA x.1) (staticPhi 1 x.2.1 x.2.2 x.1) y.1 y.2 0 0

theorem Bf_add_left (x x' : Vec × ℝ × ℝ) (y : Fields × Fields) : Bf (x + x') y = Bf x y + Bf x' y := by
  have h := rows_D (staticA x.1 + staticA x'.1) (staticPhi 1 x.2.1 x.2.2 x.1 + staticPhi 1 x'.2.1 x'.2.2 x'.1)
    (staticA x'.1) (staticPhi 1 x'.2.1 x'.2.2 x'.1) y.1 y.2 0 0
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  simp only [Bf, Prod.fst_add, Prod.snd_add, staticA_add, staticPhi_add]
  rw [sub_eq_iff_eq_add] at h
  rw [h]

theorem Bf_smul_left (c : ℝ) (x : Vec × ℝ × ℝ) (y : Fields × Fields) : Bf (c • x) y = c • Bf x y := by
  simp only [Bf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, staticA_smul, staticPhi_smul, rows_S2]

theorem Bf_add_right (x : Vec × ℝ × ℝ) (y y' : Fields × Fields) : Bf x (y + y') = Bf x y + Bf x y' := by
  simp only [Bf, Prod.fst_add, Prod.snd_add, rows_A2]

theorem Bf_smul_right (c : ℝ) (x : Vec × ℝ × ℝ) (y : Fields × Fields) : Bf x (c • y) = c • Bf x y := by
  simp only [Bf, Prod.smul_fst, Prod.smul_snd, rows_M2]

/-- Fibre map at fixed background difference. -/
noncomputable def Bx (x : Vec × ℝ × ℝ) : (Fields × Fields) →ₗ[ℝ] KWAlignedAugmentedSource.Value where
  toFun := Bf x
  map_add' := Bf_add_right x
  map_smul' c y := Bf_smul_right c x y

noncomputable def Bl : (Vec × ℝ × ℝ) →ₗ[ℝ] ((Fields × Fields) →L[ℝ] KWAlignedAugmentedSource.Value) where
  toFun x := LinearMap.toContinuousLinearMap (Bx x)
  map_add' x x' := ContinuousLinearMap.ext fun y => Bf_add_left x x' y
  map_smul' c x := ContinuousLinearMap.ext fun y => Bf_smul_left c x y

/-- The continuous bilinear expansion map. -/
noncomputable def Bc : (Vec × ℝ × ℝ) →L[ℝ] ((Fields × Fields) →L[ℝ] KWAlignedAugmentedSource.Value) :=
  LinearMap.toContinuousLinearMap Bl

theorem Bc_apply (x : Vec × ℝ × ℝ) (y : Fields × Fields) : Bc x y = Bf x y := rfl

theorem norm_Bf_le (x : Vec × ℝ × ℝ) (y : Fields × Fields) : ‖Bf x y‖ ≤ ‖Bc‖ * ‖x‖ * ‖y‖ := by
  rw [← Bc_apply]
  exact (Bc x).le_of_opNorm_le (Bc.le_opNorm x) y

/-- The unequal-connection expansion of `W`. -/
theorem W_expand (d : Data) (v : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point) :
    W d v p = Bf (dG d p, dS d p, dT d p) (v.1 p, v.2 p) := by
  have e : W d v p = KWA1Operator.physicalLinear (staticBackground d) v p
      - KWA1Operator.physicalLinear modelBackground v p := rfl
  rw [e, physicalLinear_rows, physicalLinear_rows, rows_D]
  have h1 : (staticBackground d).1 p - modelBackground.1 p = staticA (dG d p) := by
    show staticA (fun j => KWStaticKWReconstruction.gradient (U d) j p)
      - staticA (fun j => KWStaticKWReconstruction.gradient u2pt j p) = _
    rw [staticA_sub]; rfl
  have h2 : (staticBackground d).2 p - modelBackground.2 p = staticPhi 1 (dS d p) (dT d p) (dG d p) := by
    show staticPhi (Real.exp (-U d p)) (KWTargetApproximation.Pr d p) (KWTargetApproximation.Pi d p)
        (fun j => KWStaticKWReconstruction.gradient (U d) j p)
      - staticPhi (Real.exp (-u2pt p)) (Pr2 p) (Pi2 p) (fun j => KWStaticKWReconstruction.gradient u2pt j p) = _
    rw [staticPhi_sub2]; rfl
  rw [h1, h2]; rfl

/-- Core implication (no `ScalarEnd`, no `FRAME`): `HGRAD d → TailDecay d`. -/
theorem tailDecay_of_hgrad_core (d : Data) (hG : HGRAD d) : TailDecay d := by
  obtain ⟨K, R₀, ha, h⟩ := hG
  refine ⟨‖Bc‖ * K, R₀, ha, fun v p hy hr => ?_⟩
  have hR : R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) := by
    rcases le_or_lt R₀ 0 with h0 | h0
    · exact h0.trans (Real.sqrt_nonneg _)
    · linarith
  obtain ⟨h1, h2, h3⟩ := h p hy hR
  set η := R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3) + d.a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2
  have hx : p 3 * ‖(dG d p, dS d p, dT d p)‖ ≤ K * η := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_max_of_nonneg _ _ hy.le, mul_max_of_nonneg _ _ hy.le]
    exact max_le h1 (max_le h2 h3)
  rw [W_expand]
  have hB := norm_Bf_le (dG d p, dS d p, dT d p) (v.1 p, v.2 p)
  have hc : 0 ≤ ‖Bc‖ := ContinuousLinearMap.opNorm_nonneg Bc
  have hv : 0 ≤ ‖(v.1 p, v.2 p)‖ := norm_nonneg _
  calc p 3 * ‖Bf (dG d p, dS d p, dT d p) (v.1 p, v.2 p)‖
      ≤ p 3 * (‖Bc‖ * ‖(dG d p, dS d p, dT d p)‖ * ‖(v.1 p, v.2 p)‖) :=
        mul_le_mul_of_nonneg_left hB hy.le
    _ = ‖Bc‖ * (p 3 * ‖(dG d p, dS d p, dT d p)‖) * ‖(v.1 p, v.2 p)‖ := by ring
    _ ≤ ‖Bc‖ * (K * η) * ‖(v.1 p, v.2 p)‖ := by gcongr
    _ = ‖Bc‖ * K * η * ‖(v.1 p, v.2 p)‖ := by ring

/-- Card statement: `ScalarEnd d → HGRAD d → TailDecay d`, consuming `FRAME281 d`. -/
theorem tailDecay_of_scalarEnd_hgrad (d : Data) (_hS : KWRootL1eAdapter247.ScalarEnd d)
    (_hF : KWRootFrame281.FRAME281 d) (hG : HGRAD d) : TailDecay d :=
  tailDecay_of_hgrad_core d hG

/-- Same, with `FRAME281 d` discharged by the accepted `frame281` (Frame281.lean:112). -/
theorem tailDecay_of_scalarEnd_hgrad' (d : Data) (hS : KWRootL1eAdapter247.ScalarEnd d) (hG : HGRAD d) :
    TailDecay d :=
  tailDecay_of_scalarEnd_hgrad d hS (KWRootFrame281.frame281 d) hG

/-! First test / non-vacuity: the equal-connection slice `dA a` (Sat266.lean:21). -/
theorem dG_dA (a : ℝ) (p : KWTargetPerturbation.Point) : dG (dA a) p = 0 := by
  funext j; simp only [dG, U_dA, sub_self, Pi.zero_apply]

theorem dS_dA (a : ℝ) (p : KWTargetPerturbation.Point) : dS (dA a) p = -(Real.exp (-u2pt p) * a ^ 2) := by
  simp only [dS, U_dA, Pr_dA]; ring

theorem dT_dA (a : ℝ) (p : KWTargetPerturbation.Point) : dT (dA a) p = 0 := by
  simp only [dT, U_dA, Pi_dA, sub_self]

/-- Equal-connection special case of the expansion: it reduces to `W_dA` (Sat266.lean:153). -/
theorem W_expand_dA (a : ℝ) (v : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point) :
    Bf (dG (dA a) p, dS (dA a) p, dT (dA a) p) (v.1 p, v.2 p)
      = (Real.exp (-u2pt p) * a ^ 2) • L (v.1 p, v.2 p) := by
  rw [← W_expand, W_dA]

/-- Compiled non-vacuity witness: `HGRAD (dA a)` for every `a` (`K = 1`, `R₀ = 4|a|`). -/
theorem hgrad_dA (a : ℝ) : HGRAD (dA a) := by
  refine ⟨1, 4 * |a|, ?_, fun p hy hr => ?_⟩
  · show 4 * a ≤ 4 * |a|; linarith [le_abs_self a]
  have hA : (dA a).a = a := rfl
  rw [hA]
  have hr0 : 0 ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) := Real.sqrt_nonneg _
  have h4 : 0 ≤ 4 * |a| / KWScalarEnd124.rad (p 1) (p 2) (p 3) := by positivity
  have h5 : 0 ≤ a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2 := by positivity
  have hE := y_exp_le p hy
  refine ⟨?_, ?_, ?_⟩
  · rw [dG_dA, norm_zero, mul_zero]; linarith
  · rw [dS_dA, abs_neg, abs_of_nonneg (by positivity)]
    calc p 3 * (Real.exp (-u2pt p) * a ^ 2) = (p 3 * Real.exp (-u2pt p)) * a ^ 2 := by ring
      _ ≤ (1 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) * a ^ 2 := by gcongr
      _ ≤ 1 * (4 * |a| / KWScalarEnd124.rad (p 1) (p 2) (p 3)
          + a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) := by
        rw [one_div_mul_eq_div]; linarith
  · rw [dT_dA, abs_zero, mul_zero]; linarith

end KWRootTailDecayHGrad289
