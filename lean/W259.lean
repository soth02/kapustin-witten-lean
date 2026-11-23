import Gap254

/-! Job kernel-root-w-typing-lean-259. O3: `W d v p` (Gap254.lean:33) depends on `v` only through
the fibre value `(v.1 p, v.2 p)`: the derivative jets of `v` enter every row of
`KWA1Operator.physicalLinear` (A1Operator.lean:16-26) only through the additive `da i j` term of
`KWOperatorConjugation.cov` (and the analogous terms of `linearC`/`linearB`), whose coefficient
does not depend on the background, so they cancel in the difference. O2: the model root list
`[(0,0),(0,0)]` gives `z²`. -/

set_option autoImplicit false

noncomputable section

namespace KWRootWTyping259
open KWTargetApproximation KWRootL1fGap254

open KWOperatorConjugation in
/-- The eight row values of `KWA1Operator.physicalLinear` (A1Operator.lean:16-26) as a function of
background fibre `(A, P)`, correction fibre `(a, b)` and correction jets `(da, db)`. -/
noncomputable def rows (A P a b : KWStaticKWAlgebra.Fields) (da db : KWStaticKWAlgebra.Jets) :
    Fin 8 → KWStaticKWAlgebra.Vec :=
  ![linearQ A P a b da db 0 1, linearQ A P a b da db 0 2,
    linearQ A P a b da db 0 3, linearQ A P a b da db 1 2,
    linearQ A P a b da db 1 3, linearQ A P a b da db 2 3,
    linearG A P a b db, gaugeS A P a b da]

theorem physicalLinear_rows (bg v : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point) :
    KWA1Operator.physicalLinear bg v p = rows (bg.1 p) (bg.2 p) (v.1 p) (v.2 p)
      (KWStaticKWReconstruction.derivatives v.1 p) (KWStaticKWReconstruction.derivatives v.2 p) := rfl

open KWOperatorConjugation KWStaticKWAlgebra in
theorem hodge_sub_apply (F G : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge F i j - hodge G i j = hodge (F - G) i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel

open KWOperatorConjugation KWStaticKWAlgebra in
theorem linearB_diff (A₁ P₁ A₂ P₂ a b : Fields) (db db' : Jets) :
    linearB A₁ P₁ a b db - linearB A₂ P₂ a b db = linearB A₁ P₁ a b db' - linearB A₂ P₂ a b db' := by
  funext i j; simp only [Pi.sub_apply, linearB, cov]; abel

open KWOperatorConjugation KWStaticKWAlgebra in
theorem linearQ_diff (A₁ P₁ A₂ P₂ a b : Fields) (da db da' db' : Jets) (i j : Fin 4) :
    linearQ A₁ P₁ a b da db i j - linearQ A₂ P₂ a b da db i j
      = linearQ A₁ P₁ a b da' db' i j - linearQ A₂ P₂ a b da' db' i j := by
  have hC : linearC A₁ P₁ a b da i j - linearC A₂ P₂ a b da i j
      = linearC A₁ P₁ a b da' i j - linearC A₂ P₂ a b da' i j := by
    simp only [linearC, cov]; abel
  have hB : hodge (linearB A₁ P₁ a b db) i j - hodge (linearB A₂ P₂ a b db) i j
      = hodge (linearB A₁ P₁ a b db') i j - hodge (linearB A₂ P₂ a b db') i j := by
    rw [hodge_sub_apply, hodge_sub_apply, linearB_diff A₁ P₁ A₂ P₂ a b db db']
  simp only [linearQ]
  rw [add_sub_add_comm, add_sub_add_comm, hC, hB]

open KWOperatorConjugation KWStaticKWAlgebra in
theorem linearG_diff (A₁ P₁ A₂ P₂ a b : Fields) (db db' : Jets) :
    linearG A₁ P₁ a b db - linearG A₂ P₂ a b db = linearG A₁ P₁ a b db' - linearG A₂ P₂ a b db' := by
  simp only [linearG, cov]; abel

open KWOperatorConjugation KWStaticKWAlgebra in
theorem gaugeS_diff (A₁ P₁ A₂ P₂ a b : Fields) (da da' : Jets) :
    gaugeS A₁ P₁ a b da - gaugeS A₂ P₂ a b da = gaugeS A₁ P₁ a b da' - gaugeS A₂ P₂ a b da' := by
  simp only [gaugeS, cov]; abel

/-- Algebraic core of O3: the jets cancel in the difference of two backgrounds. -/
theorem rows_fibre (A₁ P₁ A₂ P₂ a b : KWStaticKWAlgebra.Fields) (da db da' db' : KWStaticKWAlgebra.Jets) :
    rows A₁ P₁ a b da db - rows A₂ P₂ a b da db = rows A₁ P₁ a b da' db' - rows A₂ P₂ a b da' db' := by
  simp only [rows, Matrix.cons_sub_cons, Matrix.empty_sub_empty,
    linearQ_diff A₁ P₁ A₂ P₂ a b da db da' db', linearG_diff A₁ P₁ A₂ P₂ a b db db',
    gaugeS_diff A₁ P₁ A₂ P₂ a b da da']

/-- O3 (fibre map): `W d v p` depends on `v` only through `(v.1 p, v.2 p)`. -/
theorem W_fibre (d : Data) (v v' : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point)
    (h1 : v.1 p = v'.1 p) (h2 : v.2 p = v'.2 p) : W d v p = W d v' p := by
  have e : ∀ u : KWTargetPerturbation.Correction, W d u p =
      KWA1Operator.physicalLinear (staticBackground d) u p - KWA1Operator.physicalLinear modelBackground u p :=
    fun _ => rfl
  rw [e v, e v', physicalLinear_rows, physicalLinear_rows, physicalLinear_rows, physicalLinear_rows, h1, h2]
  exact rows_fibre _ _ _ _ _ _ _ _ _ _

/-- O2 (model potential): the root list `[(0,0),(0,0)]` is `z² = (x + i w)²`. -/
theorem polynomial_model (x w : ℝ) :
    KWComplexRootPotential.polynomial [(0, 0), (0, 0)] x w = ((x : ℂ) + Complex.I * (w : ℂ)) ^ 2 := by
  simp [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, pow_two]

theorem Pr2_eq (p : KWStaticKWDerivatives.Point) : Pr2 p = p 1 ^ 2 - p 2 ^ 2 := by
  simp only [Pr2, KWScalarCoordinateBridge.polyRe, polynomial_model]
  simp [pow_two, Complex.mul_re]

theorem Pi2_eq (p : KWStaticKWDerivatives.Point) : Pi2 p = 2 * p 1 * p 2 := by
  simp only [Pi2, KWScalarCoordinateBridge.polyIm, polynomial_model]
  simp [pow_two, Complex.mul_im]; ring

/-- C2 (compiled negation): `TailDecay d` with the decay bound replaced by `-1` is false for every
datum, because the left side is a product of a positive height and a norm. -/
theorem tailDecay_neg1_false (d : Data) : ¬ ∃ K R₀ : ℝ, 4 * d.a ≤ R₀ ∧
    ∀ (v : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point),
      0 < p 3 → 2 * R₀ < KWScalarEnd124.rad (p 1) (p 2) (p 3) → p 3 * ‖W d v p‖ ≤ -1 := by
  rintro ⟨K, R₀, -, h⟩
  have ht : (0 : ℝ) < 2 * |R₀| + 1 := by positivity
  have hr : KWScalarEnd124.rad 0 0 (2 * |R₀| + 1) = 2 * |R₀| + 1 := by
    simp only [KWScalarEnd124.rad]
    rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (2 * |R₀| + 1) ^ 2 = (2 * |R₀| + 1) ^ 2 by ring, Real.sqrt_sq ht.le]
  have h1 := h 0 ![0, 0, 0, 2 * |R₀| + 1] ht (by
    show 2 * R₀ < KWScalarEnd124.rad 0 0 (2 * |R₀| + 1)
    rw [hr]; linarith [le_abs_self R₀])
  have h2 : 0 ≤ (2 * |R₀| + 1) * ‖W d 0 ![0, 0, 0, 2 * |R₀| + 1]‖ := mul_nonneg ht.le (norm_nonneg _)
  have h3 : (2 * |R₀| + 1) * ‖W d 0 ![0, 0, 0, 2 * |R₀| + 1]‖ ≤ -1 := h1
  linarith

end KWRootWTyping259

#print axioms KWRootWTyping259.rows_fibre
#print axioms KWRootWTyping259.W_fibre
#print axioms KWRootWTyping259.polynomial_model
#print axioms KWRootWTyping259.Pr2_eq
#print axioms KWRootWTyping259.Pi2_eq
#print axioms KWRootWTyping259.tailDecay_neg1_false
#print axioms KWRootWTyping259.hodge_sub_apply
