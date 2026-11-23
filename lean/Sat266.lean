import W259

/-! Job kernel-root-taildecay-sat-lean-266. A one-parameter datum family `dA a` (roots `±a`,
scalar `U = u₂`, every cutoff/profile field `0`) at which `W` (Gap254.lean:33) is computed exactly:
`W (dA a) v p = (exp (-u₂ p) * a²) • L (v.1 p, v.2 p)` for one fixed linear fibre map `L`.
Since `y * exp (-u₂) = 1 / (x² + w² + 4y²/3) ≤ 1 / r²`, `TailDecay (dA a)` holds with
`K = ‖L‖`, `R₀ = 4|a|`. The witness is `d0 = dA 1` (outside the junk case `a = 0`). -/

set_option autoImplicit false

noncomputable section

namespace KWRootTailDecaySat266
open KWTargetApproximation KWRootL1fGap254 KWRootWTyping259
open KWOperatorConjugation KWStaticKWAlgebra

/-- `u₂` (ScalarEnd124.lean:26) on `KWCoordinateLaplacian.Point = ℝ × ℝ × ℝ`. -/
noncomputable def u2scalar (q : KWCoordinateLaplacian.Point) : ℝ := KWScalarEnd124.u2 q.1 q.2.1 q.2.2

/-- Roots `±a`, scalar `u₂`, all other fields zero. -/
noncomputable def dA (a : ℝ) : Data :=
  { a := a, profile := 0, planarCutoff := 0, r1 := 0, r2 := 0, Y := 0, interpolation := 0,
    heightCutoff := 0, scalar := u2scalar }

/-- The witness datum. -/
noncomputable def d0 : Data := dA 1

theorem U_dA (a : ℝ) : U (dA a) = u2pt := rfl

theorem Pr_dA (a : ℝ) (p : KWStaticKWDerivatives.Point) :
    KWTargetApproximation.Pr (dA a) p = Pr2 p - a ^ 2 := by
  rw [Pr2_eq]
  simp [KWTargetApproximation.Pr, roots, dA, KWScalarCoordinateBridge.polyRe,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, Complex.mul_re]
  ring

theorem Pi_dA (a : ℝ) (p : KWStaticKWDerivatives.Point) :
    KWTargetApproximation.Pi (dA a) p = Pi2 p := by
  rw [Pi2_eq]
  simp [KWTargetApproximation.Pi, roots, dA, KWScalarCoordinateBridge.polyIm,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, Complex.mul_im]
  ring

/-- Unit Higgs difference direction: `staticPhi h (pr - c) pi g - staticPhi h pr pi g = (h c) • (-Delta)`. -/
noncomputable def Delta : Fields := ![0, ![0, -1, 0], ![0, 0, -1], 0]

theorem br_zero_left (y : Vec) : bracket 0 y = 0 := by
  funext i; fin_cases i <;> simp [bracket]
theorem br_add_left (x x' y : Vec) : bracket (x + x') y = bracket x y + bracket x' y := by
  funext i; fin_cases i <;> simp [bracket] <;> ring
theorem br_add_right (x y y' : Vec) : bracket x (y + y') = bracket x y + bracket x y' := by
  funext i; fin_cases i <;> simp [bracket] <;> ring
theorem br_sub_left (x x' y : Vec) : bracket (x - x') y = bracket x y - bracket x' y := by
  funext i; fin_cases i <;> simp [bracket] <;> ring
theorem br_sub_right (x y y' : Vec) : bracket x (y - y') = bracket x y - bracket x y' := by
  funext i; fin_cases i <;> simp [bracket] <;> ring
theorem br_smul_left (c : ℝ) (x y : Vec) : bracket (c • x) y = c • bracket x y := by
  funext i; fin_cases i <;> simp [bracket] <;> ring
theorem br_smul_right (c : ℝ) (x y : Vec) : bracket x (c • y) = c • bracket x y := by
  funext i; fin_cases i <;> simp [bracket] <;> ring

theorem hodge_add_apply (F G : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (F + G) i j = hodge F i j + hodge G i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel
theorem hodge_smul_apply (c : ℝ) (F : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (c • F) i j = c • hodge F i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge]

/-! Background difference (generic `A`, jets): `rows A P - rows A P' = rows 0 (P - P') 0 0`. -/
theorem C_Q (A P P' a b : Fields) (da : Jets) (i j : Fin 4) :
    linearC A P a b da i j - linearC A P' a b da i j = linearC 0 (P - P') a b 0 i j := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem B_Q (A P P' a b : Fields) (db : Jets) :
    linearB A P a b db - linearB A P' a b db = linearB 0 (P - P') a b 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_Q (A P P' a b : Fields) (da db : Jets) (i j : Fin 4) :
    linearQ A P a b da db i j - linearQ A P' a b da db i j = linearQ 0 (P - P') a b 0 0 i j := by
  simp only [linearQ]
  rw [add_sub_add_comm, C_Q, hodge_sub_apply, B_Q]
theorem G_Q (A P P' a b : Fields) (db : Jets) :
    linearG A P a b db - linearG A P' a b db = linearG 0 (P - P') a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_Q (A P P' a b : Fields) (da : Jets) :
    gaugeS A P a b da - gaugeS A P' a b da = gaugeS 0 (P - P') a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem rows_Q (A P P' a b : Fields) (da db : Jets) :
    rows A P a b da db - rows A P' a b da db = rows 0 (P - P') a b 0 0 := by
  simp only [rows, Matrix.cons_sub_cons, Matrix.empty_sub_empty, Q_Q, G_Q, S_Q]

/-! Homogeneity in the background. -/
theorem B_S (c : ℝ) (P a b : Fields) : linearB 0 (c • P) a b 0 = c • linearB 0 P a b 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_S (c : ℝ) (P a b : Fields) (i j : Fin 4) :
    linearQ 0 (c • P) a b 0 0 i j = c • linearQ 0 P a b 0 0 i j := by
  simp only [linearQ]; rw [B_S, hodge_smul_apply, smul_add]; congr 1; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem G_S (c : ℝ) (P a b : Fields) : linearG 0 (c • P) a b 0 = c • linearG 0 P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_S (c : ℝ) (P a b : Fields) : gaugeS 0 (c • P) a b 0 = c • gaugeS 0 P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem rows_S (c : ℝ) (P a b : Fields) : rows 0 (c • P) a b 0 0 = c • rows 0 P a b 0 0 := by
  simp only [rows, Matrix.smul_cons, Matrix.smul_empty, Q_S, G_S, S_S]

/-! Additivity and homogeneity in the correction fibre. -/
theorem B_A (P a b a' b' : Fields) :
    linearB 0 P (a + a') (b + b') 0 = linearB 0 P a b 0 + linearB 0 P a' b' 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_A (P a b a' b' : Fields) (i j : Fin 4) :
    linearQ 0 P (a + a') (b + b') 0 0 i j = linearQ 0 P a b 0 0 i j + linearQ 0 P a' b' 0 0 i j := by
  simp only [linearQ]; rw [B_A, hodge_add_apply]; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem G_A (P a b a' b' : Fields) :
    linearG 0 P (a + a') (b + b') 0 = linearG 0 P a b 0 + linearG 0 P a' b' 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_A (P a b a' b' : Fields) :
    gaugeS 0 P (a + a') (b + b') 0 = gaugeS 0 P a b 0 + gaugeS 0 P a' b' 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem B_M (c : ℝ) (P a b : Fields) : linearB 0 P (c • a) (c • b) 0 = c • linearB 0 P a b 0 := by
  funext i j; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem Q_M (c : ℝ) (P a b : Fields) (i j : Fin 4) :
    linearQ 0 P (c • a) (c • b) 0 0 i j = c • linearQ 0 P a b 0 0 i j := by
  simp only [linearQ]; rw [B_M, hodge_smul_apply, smul_add]; congr 1; simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem G_M (c : ℝ) (P a b : Fields) : linearG 0 P (c • a) (c • b) 0 = c • linearG 0 P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel
theorem S_M (c : ℝ) (P a b : Fields) : gaugeS 0 P (c • a) (c • b) 0 = c • gaugeS 0 P a b 0 := by
  simp only [linearC, linearB, cov, linearG, gaugeS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, br_zero_left, br_add_left, br_add_right, br_sub_left, br_sub_right, br_smul_left, br_smul_right, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;> abel

theorem rowsL_add (a b a' b' : Fields) :
    rows 0 Delta (a + a') (b + b') 0 0 = rows 0 Delta a b 0 0 + rows 0 Delta a' b' 0 0 := by
  simp only [rows, Matrix.cons_add_cons, Matrix.empty_add_empty, Q_A, G_A, S_A]

theorem rowsL_smul (c : ℝ) (a b : Fields) :
    rows 0 Delta (c • a) (c • b) 0 0 = c • rows 0 Delta a b 0 0 := by
  simp only [rows, Matrix.smul_cons, Matrix.smul_empty, Q_M, G_M, S_M]

theorem staticPhi_sub (h pr pi c : ℝ) (g : Vec) :
    staticPhi h (pr - c) pi g - staticPhi h pr pi g = (h * c) • Delta := by
  funext i k; fin_cases i <;> fin_cases k <;> simp [staticPhi, Delta] <;> ring

theorem rows_staticPhi_sub (A : Fields) (h pr pi c : ℝ) (g : Vec) (a b : Fields) (da db : Jets) :
    rows A (staticPhi h (pr - c) pi g) a b da db - rows A (staticPhi h pr pi g) a b da db
      = (h * c) • rows 0 Delta a b 0 0 := by
  rw [rows_Q, staticPhi_sub, rows_S]

/-- The fixed fibre map. -/
noncomputable def L : (Fields × Fields) →ₗ[ℝ] KWAlignedAugmentedSource.Value where
  toFun x := rows 0 Delta x.1 x.2 0 0
  map_add' x y := rowsL_add x.1 x.2 y.1 y.2
  map_smul' c x := rowsL_smul c x.1 x.2

noncomputable def Lc : (Fields × Fields) →L[ℝ] KWAlignedAugmentedSource.Value :=
  LinearMap.toContinuousLinearMap L

/-- Exact form of `W` on the family. -/
theorem W_dA (a : ℝ) (v : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point) :
    W (dA a) v p = (Real.exp (-u2pt p) * a ^ 2) • L (v.1 p, v.2 p) := by
  have e : W (dA a) v p = KWA1Operator.physicalLinear (staticBackground (dA a)) v p
      - KWA1Operator.physicalLinear modelBackground v p := rfl
  rw [e, physicalLinear_rows, physicalLinear_rows]
  have h1 : (staticBackground (dA a)).1 p = modelBackground.1 p := rfl
  have h2 : (staticBackground (dA a)).2 p = staticPhi (Real.exp (-u2pt p)) (Pr2 p - a ^ 2) (Pi2 p)
      (fun j => KWStaticKWReconstruction.gradient u2pt j p) := by
    show staticPhi (Real.exp (-U (dA a) p)) (KWTargetApproximation.Pr (dA a) p)
      (KWTargetApproximation.Pi (dA a) p) (fun j => KWStaticKWReconstruction.gradient (U (dA a)) j p) = _
    rw [Pr_dA, Pi_dA]; rfl
  have h3 : modelBackground.2 p = staticPhi (Real.exp (-u2pt p)) (Pr2 p) (Pi2 p)
      (fun j => KWStaticKWReconstruction.gradient u2pt j p) := rfl
  rw [h1, h2, h3, rows_staticPhi_sub]
  rfl

/-- `y * exp (-u₂) ≤ 1 / r²` on `y > 0`. -/
theorem y_exp_le (p : KWTargetPerturbation.Point) (hy : 0 < p 3) :
    p 3 * Real.exp (-u2pt p) ≤ 1 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2 := by
  have hs : 0 < p 3 * (p 1 ^ 2 + p 2 ^ 2) + 4 * p 3 ^ 3 / 3 := by positivity
  have hr : KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    simp only [KWScalarEnd124.rad]; rw [Real.sq_sqrt (by positivity)]
  have hq : 0 < p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
  have hu : Real.exp (-u2pt p) = (p 3 * (p 1 ^ 2 + p 2 ^ 2) + 4 * p 3 ^ 3 / 3)⁻¹ := by
    simp only [u2pt, KWScalarEnd124.u2]; rw [Real.exp_neg, Real.exp_log hs]
  rw [hr, hu, ← div_eq_mul_inv, div_le_div_iff₀ hs hq]
  nlinarith [pow_pos hy 3]

/-- Main (2): `TailDecay (dA a)` for every `a`, with `K = ‖Lc‖`, `R₀ = 4|a|`. -/
theorem tailDecay_dA (a : ℝ) : TailDecay (dA a) := by
  refine ⟨‖Lc‖, 4 * |a|, ?_, ?_⟩
  · show 4 * a ≤ 4 * |a|
    linarith [le_abs_self a]
  intro v p hy hr
  have hA : (dA a).a = a := rfl
  rw [hA, W_dA, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr0 : 0 < KWScalarEnd124.rad (p 1) (p 2) (p 3) := by
    have : 0 ≤ 4 * |a| := by positivity
    linarith
  have hL : ‖L (v.1 p, v.2 p)‖ ≤ ‖Lc‖ * ‖(v.1 p, v.2 p)‖ := Lc.le_opNorm _
  have hE := y_exp_le p hy
  have hK : 0 ≤ ‖Lc‖ * ‖(v.1 p, v.2 p)‖ := by positivity
  have h4 : 0 ≤ 4 * |a| / KWScalarEnd124.rad (p 1) (p 2) (p 3) := by positivity
  calc p 3 * (Real.exp (-u2pt p) * a ^ 2 * ‖L (v.1 p, v.2 p)‖)
      = (p 3 * Real.exp (-u2pt p)) * a ^ 2 * ‖L (v.1 p, v.2 p)‖ := by ring
    _ ≤ (1 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) * a ^ 2 * (‖Lc‖ * ‖(v.1 p, v.2 p)‖) := by
        gcongr
    _ = a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2 * (‖Lc‖ * ‖(v.1 p, v.2 p)‖) := by ring
    _ ≤ (4 * |a| / KWScalarEnd124.rad (p 1) (p 2) (p 3)
          + a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) * (‖Lc‖ * ‖(v.1 p, v.2 p)‖) := by
        gcongr; linarith
    _ = ‖Lc‖ * (4 * |a| / KWScalarEnd124.rad (p 1) (p 2) (p 3)
          + a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) * ‖(v.1 p, v.2 p)‖ := by ring

/-- The explicit correction used by the nonzero witness: `a = 0`, `b i = e₂` for every `i`. -/
noncomputable def v0 : KWTargetPerturbation.Correction := (fun _ => 0, fun _ _ => ![0, 0, 1])

/-- Row 7 (`gaugeS`), component 0 of `W (dA a) v0 p` is `-(exp (-u₂ p) a²)`, at every point. -/
theorem W_dA_v0 (a : ℝ) (p : KWTargetPerturbation.Point) :
    W (dA a) v0 p 7 0 = -(Real.exp (-u2pt p) * a ^ 2) := by
  rw [W_dA]
  simp [L, v0, rows, gaugeS, cov, bracket, Delta]

/-- Main (1): at `d0`, `W d0 v0 p ≠ 0` at every point `p` (e.g. `p = 0`). -/
theorem W_d0_ne (p : KWTargetPerturbation.Point) : W d0 v0 p ≠ 0 := by
  intro h
  have := W_dA_v0 1 p
  rw [show dA 1 = d0 from rfl, h] at this
  have hp : 0 < Real.exp (-u2pt p) * 1 ^ 2 := by positivity
  have h0 : (0 : KWAlignedAugmentedSource.Value) 7 0 = 0 := rfl
  linarith

/-- Exported primary statement: `d0` is outside the junk case (`d0.a ≠ 0`), `W d0` is nonzero at an
explicit correction and point, and `TailDecay d0` holds. -/
theorem taildecay_sat_d0 :
    d0.a ≠ 0 ∧ (∃ (v : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point), W d0 v p ≠ 0)
      ∧ TailDecay d0 :=
  ⟨by norm_num [d0, dA], ⟨v0, 0, W_d0_ne 0⟩, tailDecay_dA 1⟩

end KWRootTailDecaySat266

#print KWRootL1fGap254.TailDecay
#print KWRootL1fGap254.W
#print KWRootL1fGap254.modelBackground
#print KWTargetApproximation.Data
#print axioms KWRootTailDecaySat266.Pr_dA
#print axioms KWRootTailDecaySat266.Pi_dA
#print axioms KWRootTailDecaySat266.rows_staticPhi_sub
#print axioms KWRootTailDecaySat266.L
#print axioms KWRootTailDecaySat266.W_dA
#print axioms KWRootTailDecaySat266.y_exp_le
#print axioms KWRootTailDecaySat266.tailDecay_dA
#print axioms KWRootTailDecaySat266.W_dA_v0
#print axioms KWRootTailDecaySat266.W_d0_ne
#print axioms KWRootTailDecaySat266.taildecay_sat_d0
