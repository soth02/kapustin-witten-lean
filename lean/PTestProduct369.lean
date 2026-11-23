import A3StaticTimeSplit
import Mathlib.Analysis.Calculus.FDeriv.Pi

set_option autoImplicit false
noncomputable section

namespace KWPTestProduct369
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWDerivatives KWStaticKWReconstruction
open KWAlignedAugmentedSource KWA3StaticTimeSplit

namespace ProofLocal
open KWOperatorConjugation KWPrincipalSymbol

theorem bracket_add_left (a a' b : Vec) : bracket (a + a') b = bracket a b + bracket a' b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem bracket_add_right (a b b' : Vec) : bracket a (b + b') = bracket a b + bracket a b' := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem bracket_smul_left (c : ℝ) (a b : Vec) : bracket (c • a) b = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem bracket_smul_right (c : ℝ) (a b : Vec) : bracket a (c • b) = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem hodge_add (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (B + B') i j = hodge B i j + hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel
theorem hodge_smul (c : ℝ) (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (c • B) i j = c • hodge B i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge]

theorem linearB_add (A P a b a' b' : Fields) (db db' : Jets) :
    linearB A P (a + a') (b + b') (db + db') = linearB A P a b db + linearB A P a' b' db' := by
  funext i j
  simp only [linearB, cov, Pi.add_apply, bracket_add_left, bracket_add_right]; abel
theorem linearB_smul (A P a b : Fields) (db : Jets) (c : ℝ) :
    linearB A P (c • a) (c • b) (c • db) = c • linearB A P a b db := by
  funext i j
  simp only [linearB, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right, smul_add, smul_sub]

theorem linearQ_add (A P a b a' b' : Fields) (da db da' db' : Jets) (i j : Fin 4) :
    linearQ A P (a + a') (b + b') (da + da') (db + db') i j =
      linearQ A P a b da db i j + linearQ A P a' b' da' db' i j := by
  simp only [linearQ, linearC, cov, Pi.add_apply, bracket_add_left, bracket_add_right,
    linearB_add, hodge_add]; abel
theorem linearQ_smul (A P a b : Fields) (da db : Jets) (c : ℝ) (i j : Fin 4) :
    linearQ A P (c • a) (c • b) (c • da) (c • db) i j = c • linearQ A P a b da db i j := by
  simp only [linearQ, linearC, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right,
    linearB_smul, hodge_smul, smul_add, smul_sub]

theorem linearG_add (A P a b a' b' : Fields) (db db' : Jets) :
    linearG A P (a + a') (b + b') (db + db') = linearG A P a b db + linearG A P a' b' db' := by
  simp only [linearG, cov, Pi.add_apply, bracket_add_left, bracket_add_right]; abel
theorem linearG_smul (A P a b : Fields) (db : Jets) (c : ℝ) :
    linearG A P (c • a) (c • b) (c • db) = c • linearG A P a b db := by
  simp only [linearG, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right, smul_add, smul_neg]

theorem gaugeS_add (A P a b a' b' : Fields) (da da' : Jets) :
    gaugeS A P (a + a') (b + b') (da + da') = gaugeS A P a b da + gaugeS A P a' b' da' := by
  simp only [gaugeS, cov, Pi.add_apply, bracket_add_left, bracket_add_right]; abel
theorem gaugeS_smul (A P a b : Fields) (da : Jets) (c : ℝ) :
    gaugeS A P (c • a) (c • b) (c • da) = c • gaugeS A P a b da := by
  simp only [gaugeS, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right, smul_add]

theorem orderedRows_add (A P a b a' b' : Fields) (da db da' db' : Jets) :
    orderedRows A P (a + a') (b + b') (da + da') (db + db') =
      orderedRows A P a b da db + orderedRows A P a' b' da' db' := by
  simp only [orderedRows, linearQ_add, linearG_add, gaugeS_add, Matrix.cons_add_cons,
    Matrix.empty_add_empty]

theorem orderedRows_smul (A P a b : Fields) (da db : Jets) (c : ℝ) :
    orderedRows A P (c • a) (c • b) (c • da) (c • db) = c • orderedRows A P a b da db := by
  simp only [orderedRows, linearQ_smul, linearG_smul, gaugeS_smul, Matrix.smul_cons,
    Matrix.smul_empty]

theorem normalize_add (x y : KWAlignedAugmentedSource.Value) : KWA3StaticTimeSplit.normalize (x + y) = KWA3StaticTimeSplit.normalize x + KWA3StaticTimeSplit.normalize y := by
  funext r k; fin_cases r <;> simp [KWA3StaticTimeSplit.normalize] <;> ring

theorem normalize_smul (c : ℝ) (x : KWAlignedAugmentedSource.Value) : KWA3StaticTimeSplit.normalize (c • x) = c • KWA3StaticTimeSplit.normalize x := by
  funext r k; fin_cases r <;> simp [KWA3StaticTimeSplit.normalize]

end ProofLocal

/-- Time-only scalar multiplication on the literal correction carrier. -/
noncomputable def prodCorr (φ : ℝ → ℝ) (w : Correction) : Correction :=
  (fun p i k => φ (p 0) * w.1 p i k,
   fun p i k => φ (p 0) * w.2 p i k)

theorem update_spatial_time (p : KWStaticKWDerivatives.Point) (axis : Fin 4) (haxis : axis ≠ 0) (s : ℝ) :
    (Function.update p axis s) 0 = p 0 := by
  simp [Function.update, Ne.symm haxis]

/-- Unconditional: the derivative of a real constant multiple is totalized correctly. -/
theorem coordDeriv_spatial_product (φ : ℝ → ℝ) (f : KWStaticKWDerivatives.Point → ℝ)
    (p : KWStaticKWDerivatives.Point) (axis : Fin 4) (haxis : axis ≠ 0) :
    coordDeriv (fun q => φ (q 0) * f q) p axis = φ (p 0) * coordDeriv f p axis := by
  change deriv (fun s => φ ((Function.update p axis s) 0) *
    f (Function.update p axis s)) (p axis) =
    φ (p 0) * deriv (fun s => f (Function.update p axis s)) (p axis)
  simp_rw [update_spatial_time p axis haxis]
  exact deriv_const_mul_field (𝕜 := ℝ) (φ (p 0))

theorem spatial_fst (φ : ℝ → ℝ) (w : Correction) (p : KWStaticKWDerivatives.Point)
    (axis : Fin 4) (haxis : axis ≠ 0) (i : Fin 4) (k : Fin 3) :
    derivatives (prodCorr φ w).1 p axis i k = φ (p 0) * derivatives w.1 p axis i k :=
  coordDeriv_spatial_product φ (fun q => w.1 q i k) p axis haxis

theorem spatial_snd (φ : ℝ → ℝ) (w : Correction) (p : KWStaticKWDerivatives.Point)
    (axis : Fin 4) (haxis : axis ≠ 0) (i : Fin 4) (k : Fin 3) :
    derivatives (prodCorr φ w).2 p axis i k = φ (p 0) * derivatives w.2 p axis i k :=
  coordDeriv_spatial_product φ (fun q => w.2 q i k) p axis haxis

theorem coordDeriv_time_product (φ : ℝ → ℝ) (f : KWStaticKWDerivatives.Point → ℝ) (p : KWStaticKWDerivatives.Point)
    (hφ : DifferentiableAt ℝ φ (p 0))
    (hf : DifferentiableAt ℝ (slice f p 0) (p 0)) :
    coordDeriv (fun q => φ (q 0) * f q) p 0 =
      deriv φ (p 0) * f p + φ (p 0) * coordDeriv f p 0 := by
  simpa only [coordDeriv, slice, Function.update_self, Function.update_eq_self] using
    (deriv_mul hφ hf)

theorem time_fst (φ : ℝ → ℝ) (w : Correction) (p : KWStaticKWDerivatives.Point) (i : Fin 4) (k : Fin 3)
    (hφ : DifferentiableAt ℝ φ (p 0))
    (hw : DifferentiableAt ℝ (slice (fun q => w.1 q i k) p 0) (p 0)) :
    derivatives (prodCorr φ w).1 p 0 i k =
      deriv φ (p 0) * w.1 p i k + φ (p 0) * derivatives w.1 p 0 i k :=
  coordDeriv_time_product φ (fun q => w.1 q i k) p hφ hw

theorem time_snd (φ : ℝ → ℝ) (w : Correction) (p : KWStaticKWDerivatives.Point) (i : Fin 4) (k : Fin 3)
    (hφ : DifferentiableAt ℝ φ (p 0))
    (hw : DifferentiableAt ℝ (slice (fun q => w.2 q i k) p 0) (p 0)) :
    derivatives (prodCorr φ w).2 p 0 i k =
      deriv φ (p 0) * w.2 p i k + φ (p 0) * derivatives w.2 p 0 i k :=
  coordDeriv_time_product φ (fun q => w.2 q i k) p hφ hw

theorem spatial_array (φ : ℝ → ℝ) (A : KWStaticKWReconstruction.Field) (p : KWStaticKWDerivatives.Point) :
    spatialDerivatives (fun q i k => φ (q 0) * A q i k) p =
      φ (p 0) • spatialDerivatives A p := by
  funext axis i k
  by_cases haxis : axis = 0
  · simp [spatialDerivatives, haxis]
  · simp only [spatialDerivatives, haxis, if_false, Pi.smul_apply, smul_eq_mul,
      derivatives]
    exact coordDeriv_spatial_product φ (fun q => A q i k) p axis haxis

theorem transverse_product (φ : ℝ → ℝ) (w : Correction) (d : Data) (p : KWStaticKWDerivatives.Point) :
    transverseAt d (prodCorr φ w) p = φ (p 0) • transverseAt d w p := by
  have ha : (prodCorr φ w).1 p = φ (p 0) • w.1 p := rfl
  have hb : (prodCorr φ w).2 p = φ (p 0) • w.2 p := rfl
  have hda : spatialDerivatives (prodCorr φ w).1 p = φ (p 0) • spatialDerivatives w.1 p :=
    spatial_array φ w.1 p
  have hdb : spatialDerivatives (prodCorr φ w).2 p = φ (p 0) • spatialDerivatives w.2 p :=
    spatial_array φ w.2 p
  unfold transverseAt
  rw [ha, hb, hda, hdb, ProofLocal.orderedRows_smul,
    ProofLocal.normalize_smul]

theorem slice_differentiable (f : KWStaticKWDerivatives.Point → ℝ) (hf : Differentiable ℝ f) (p : KWStaticKWDerivatives.Point)
    (axis : Fin 4) : DifferentiableAt ℝ (slice f p axis) (p axis) := by
  have hs : DifferentiableAt ℝ f (Function.update p axis (p axis)) := by
    simpa only [Function.update_eq_self] using hf p
  simpa only [slice] using
    hs.comp (p axis) (hasFDerivAt_update (𝕜 := ℝ) p (i := axis) (p axis)).differentiableAt

theorem time_product (φ : ℝ → ℝ) (w : Correction)
    (hφ : Differentiable ℝ φ)
    (ha : ∀ i k, Differentiable ℝ (fun p => w.1 p i k))
    (hb : ∀ i k, Differentiable ℝ (fun p => w.2 p i k)) (p : KWStaticKWDerivatives.Point) :
    timeDerivative (prodCorr φ w) p =
      deriv φ (p 0) • ![w.1 p 0, w.1 p 1, w.1 p 2, w.1 p 3,
        w.2 p 0, w.2 p 1, w.2 p 2, w.2 p 3] + φ (p 0) • timeDerivative w p := by
  have h1 := fun i k => time_fst φ w p i k (hφ (p 0))
    (slice_differentiable (fun q => w.1 q i k) (ha i k) p 0)
  have h2 := fun i k => time_snd φ w p i k (hφ (p 0))
    (slice_differentiable (fun q => w.2 q i k) (hb i k) p 0)
  funext r k
  fin_cases r <;> simp [timeDerivative, h1, h2, Pi.smul_apply, smul_eq_mul]

/-- Literal P1a consumer: both rows, same datum and point, no analytic residual. -/
theorem P1a (φ : ℝ → ℝ) (w : Correction)
    (hφ : Differentiable ℝ φ)
    (ha : ∀ i k, Differentiable ℝ (fun p => w.1 p i k))
    (hb : ∀ i k, Differentiable ℝ (fun p => w.2 p i k)) (d : Data) (p : KWStaticKWDerivatives.Point) :
    transverseAt d (prodCorr φ w) p = φ (p 0) • transverseAt d w p ∧
    timeDerivative (prodCorr φ w) p =
      deriv φ (p 0) • ![w.1 p 0, w.1 p 1, w.1 p 2, w.1 p 3,
        w.2 p 0, w.2 p 1, w.2 p 2, w.2 p 3] + φ (p 0) • timeDerivative w p :=
  ⟨transverse_product φ w d p, time_product φ w hφ ha hb p⟩

end KWPTestProduct369
