import MTheta307

/-!
# Job 341 (ENERGY-STEPC3-ZERON-MTH-Lean): `ZeroN d D dD θ (Mth d θ gth)` for differentiable `θ`

* `gth θ z = Fin.cases 0 (spatialCoordDeriv θ z)` (323 STATEMENT, frozen slot);
* (b1) `jets_rot`: product/chain rule for the jets of `KWLeafO112.rotT (-θ q) (W q i)`;
* (b2) `rot_bracket`, `rotRows`: `KWLeafO112.rotT` equivariance of `bracket` and of `orderedRows`;
* (c) `ZeroN_Mth`, closed through 269 `rowsWith_eq`, `normalize_sub`, `orderedRows_bg_diff`;
* corollaries for `ContDiff θ` and `HTheta` (the `θ_D` instance of 295).
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWZeroNMth341

open KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation

/-- The frozen gradient slot (323 STATEMENT.md): time entry 0, spatial entry `j+1` = `∂_j θ`. -/
def gth (θ : SpatialPoint → ℝ) (z : SpatialPoint) : Fin 4 → ℝ :=
  Fin.cases 0 (fun j => spatialCoordDeriv θ z j)

/-! ## 1. `KWLeafO112.rotT` algebra -/

theorem rot_add (t : ℝ) (u v : Vec) : KWLeafO112.rotT t (u + v) = KWLeafO112.rotT t u + KWLeafO112.rotT t v := by
  funext k; fin_cases k <;> simp [KWLeafO112.rotT] <;> ring
theorem rot_sub (t : ℝ) (u v : Vec) : KWLeafO112.rotT t (u - v) = KWLeafO112.rotT t u - KWLeafO112.rotT t v := by
  funext k; fin_cases k <;> simp [KWLeafO112.rotT] <;> ring
theorem rot_neg (t : ℝ) (u : Vec) : KWLeafO112.rotT t (-u) = -KWLeafO112.rotT t u := by
  funext k; fin_cases k <;> simp [KWLeafO112.rotT] <;> ring
theorem rot_zero (t : ℝ) : KWLeafO112.rotT t 0 = 0 := by
  funext k; fin_cases k <;> simp [KWLeafO112.rotT]

theorem rot_bracket (t : ℝ) (a b : Vec) : KWLeafO112.rotT t (bracket a b) = bracket (KWLeafO112.rotT t a) (KWLeafO112.rotT t b) := by
  have h := Real.sin_sq_add_cos_sq t
  funext k; fin_cases k <;> simp [KWLeafO112.rotT, bracket] <;>
    first
    | ring1
    | linear_combination (-(a 1 * b 2 - a 2 * b 1)) * h
    | linear_combination (a 1 * b 2 - a 2 * b 1) * h

theorem rot_rot_neg (t : ℝ) (u : Vec) : KWLeafO112.rotT t (KWLeafO112.rotT (-t) u) = u := by
  have h := Real.sin_sq_add_cos_sq t
  funext k; fin_cases k <;> simp [KWLeafO112.rotT] <;>
    first
    | ring1
    | linear_combination (u 1) * h
    | linear_combination (-u 1) * h
    | linear_combination (u 2) * h
    | linear_combination (-u 2) * h

/-! ## 2. Equivariance of the 269 rows (mirror of `OperatorConjugation` conjugation lemmas) -/

def rF (t : ℝ) (A : Fields) : Fields := fun i => KWLeafO112.rotT t (A i)
def rJ (t : ℝ) (dA : Jets) : Jets := fun i j => KWLeafO112.rotT t (dA i j)

theorem rcov (t : ℝ) (A a : Fields) (da : Jets) (i j : Fin 4) :
    cov (rF t A) (rF t a) (rJ t da) i j = KWLeafO112.rotT t (cov A a da i j) := by
  simp only [cov, rF, rJ, rot_bracket, rot_add]
theorem rC (t : ℝ) (A P a b : Fields) (da : Jets) (i j : Fin 4) :
    linearC (rF t A) (rF t P) (rF t a) (rF t b) (rJ t da) i j = KWLeafO112.rotT t (linearC A P a b da i j) := by
  simp only [linearC, rcov, rF, rot_bracket, rot_sub]
theorem rB (t : ℝ) (A P a b : Fields) (db : Jets) (i j : Fin 4) :
    linearB (rF t A) (rF t P) (rF t a) (rF t b) (rJ t db) i j = KWLeafO112.rotT t (linearB A P a b db i j) := by
  simp only [linearB, rcov, rF, rot_bracket, rot_sub, rot_add]
theorem rhodge (t : ℝ) (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun k l => KWLeafO112.rotT t (B k l)) i j = KWLeafO112.rotT t (hodge B i j) := by
  fin_cases i <;> fin_cases j <;> simp [hodge, rot_neg, rot_zero]
theorem rQ (t : ℝ) (A P a b : Fields) (da db : Jets) (i j : Fin 4) :
    linearQ (rF t A) (rF t P) (rF t a) (rF t b) (rJ t da) (rJ t db) i j =
      KWLeafO112.rotT t (linearQ A P a b da db i j) := by
  have hb : linearB (rF t A) (rF t P) (rF t a) (rF t b) (rJ t db) =
      fun k l => KWLeafO112.rotT t (linearB A P a b db k l) := by
    funext k l; exact rB t A P a b db k l
  simp only [linearQ, rC, hb, rhodge, rot_add]
theorem rG (t : ℝ) (A P a b : Fields) (db : Jets) :
    linearG (rF t A) (rF t P) (rF t a) (rF t b) (rJ t db) = KWLeafO112.rotT t (linearG A P a b db) := by
  simp only [linearG, rcov, rF, rot_bracket, rot_neg, rot_add]
theorem rS (t : ℝ) (A P a b : Fields) (da : Jets) :
    gaugeS (rF t A) (rF t P) (rF t a) (rF t b) (rJ t da) = KWLeafO112.rotT t (gaugeS A P a b da) := by
  simp only [gaugeS, rcov, rF, rot_bracket, rot_add]

theorem rotRows (t : ℝ) (A P a b : Fields) (da db : Jets) :
    (fun r => KWLeafO112.rotT t (KWPrincipalSymbol.orderedRows A P a b da db r)) =
      KWPrincipalSymbol.orderedRows (rF t A) (rF t P) (rF t a) (rF t b) (rJ t da) (rJ t db) := by
  funext r
  fin_cases r
  exacts [(rQ t A P a b da db 0 1).symm, (rQ t A P a b da db 0 2).symm, (rQ t A P a b da db 0 3).symm,
    (rQ t A P a b da db 1 2).symm, (rQ t A P a b da db 1 3).symm, (rQ t A P a b da db 2 3).symm,
    (rG t A P a b db).symm, (rS t A P a b da).symm]

theorem rot_normalize (t : ℝ) (X : Fin 8 → Vec) (r : Fin 8) :
    KWLeafO112.rotT t (KWA3StaticTimeSplit.normalize X r) = KWA3StaticTimeSplit.normalize (fun r => KWLeafO112.rotT t (X r)) r := by
  rw [KWEnergyStepC3WDNorm265.normalize_rows, KWEnergyStepC3WDNorm265.normalize_rows]
  fin_cases r <;> simp [rot_neg]

/-! ## 3. `A_d` is `e₀`-valued -/

theorem rot_Ad (d : KWTargetApproximation.Data) (t : ℝ) (z : SpatialPoint) (l : Fin 4) :
    KWLeafO112.rotT t ((staticSliceBackground d).1 z l) = (staticSliceBackground d).1 z l := by
  funext k
  fin_cases l <;> fin_cases k <;>
    simp [KWLeafO112.rotT, staticSliceBackground, restrictCorrection, KWTargetApproximation.staticBackground,
      KWStaticKWReconstruction.connection, KWStaticKWDerivatives.reconstructedA, staticA]

/-! ## 4. Product and chain rule for the rotated jets (card (b1)) -/

section deriv

variable (φ : ℝ → ℝ) (u : ℝ → Vec) (s φ' : ℝ) (u' : Vec)

theorem hd0 (hu : ∀ m, HasDerivAt (fun t => u t m) (u' m) s) :
    HasDerivAt (fun t => KWLeafO112.rotT (-φ t) (u t) 0) (KWLeafO112.rotT (-φ s) (u' + φ' • bracket KWMTheta307.e0 (u s)) 0) s := by
  convert hu 0 using 1
  · simp [KWLeafO112.rotT, bracket, KWMTheta307.e0]

theorem hd1 (hφ : HasDerivAt φ φ' s) (hu : ∀ m, HasDerivAt (fun t => u t m) (u' m) s) :
    HasDerivAt (fun t => KWLeafO112.rotT (-φ t) (u t) 1) (KWLeafO112.rotT (-φ s) (u' + φ' • bracket KWMTheta307.e0 (u s)) 1) s := by
  have h := ((hφ.neg.cos).mul (hu 1)).add ((hφ.neg.sin).mul (hu 2))
  convert h using 1
  simp [KWLeafO112.rotT, bracket, KWMTheta307.e0]; ring

theorem hd2 (hφ : HasDerivAt φ φ' s) (hu : ∀ m, HasDerivAt (fun t => u t m) (u' m) s) :
    HasDerivAt (fun t => KWLeafO112.rotT (-φ t) (u t) 2) (KWLeafO112.rotT (-φ s) (u' + φ' • bracket KWMTheta307.e0 (u s)) 2) s := by
  have h := ((hφ.neg.sin).mul (hu 1)).neg.add ((hφ.neg.cos).mul (hu 2))
  convert h using 1
  · funext t; simp [KWLeafO112.rotT]
  · simp [KWLeafO112.rotT, bracket, KWMTheta307.e0]; ring

theorem hasDerivAt_rot (hφ : HasDerivAt φ φ' s) (hu : ∀ m, HasDerivAt (fun t => u t m) (u' m) s) (k : Fin 3) :
    HasDerivAt (fun t => KWLeafO112.rotT (-φ t) (u t) k) (KWLeafO112.rotT (-φ s) (u' + φ' • bracket KWMTheta307.e0 (u s)) k) s := by
  fin_cases k
  exacts [hd0 φ u s φ' u' hu, hd1 φ u s φ' u' hφ hu, hd2 φ u s φ' u' hφ hu]

end deriv

theorem hasDerivAt_slice (f : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s => f (Function.update z j s)) (spatialCoordDeriv f z j) (z j) := by
  have hf' : DifferentiableAt ℝ f (Function.update z j (z j)) := by rw [Function.update_eq_self]; exact hf
  exact ((hf'.hasFDerivAt.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))).differentiableAt).hasDerivAt

/-- **(b1)** Jets of the gauge-rotated slice field, rotated back: `∂(R_{-θ} W)` seen through `R_θ`. -/
theorem jets_rot (θ : SpatialPoint → ℝ) (hθ : ∀ z, DifferentiableAt ℝ θ z) (W : SpatialPoint → Fields)
    (hW : ∀ i m, Differentiable ℝ (fun q => W q i m)) (z : SpatialPoint) (l : Fin 4) (i : Fin 4) :
    KWLeafO112.rotT (θ z) (sliceJets (fun q i => KWLeafO112.rotT (-θ q) (W q i)) z l i) =
      sliceJets W z l i + gth θ z l • bracket KWMTheta307.e0 (W z i) := by
  refine Fin.cases ?_ (fun j => ?_) l
  · funext k; fin_cases k <;> simp [sliceJets, gth, KWLeafO112.rotT]
  · have hφ := hasDerivAt_slice θ z j (hθ z)
    have hu : ∀ m, HasDerivAt (fun s => W (Function.update z j s) i m)
        (sliceJets W z j.succ i m) (z j) := fun m => hasDerivAt_slice (fun q => W q i m) z j ((hW i m) z)
    have hv : sliceJets (fun q i => KWLeafO112.rotT (-θ q) (W q i)) z j.succ i =
        KWLeafO112.rotT (-θ z) (sliceJets W z j.succ i + spatialCoordDeriv θ z j • bracket KWMTheta307.e0 (W z i)) := by
      funext k
      have H := (hasDerivAt_rot (fun s => θ (Function.update z j s)) (fun s => W (Function.update z j s) i)
        (z j) (spatialCoordDeriv θ z j) (sliceJets W z j.succ i) hφ hu k).deriv
      simp only [Function.update_eq_self] at H
      exact H
    rw [hv, rot_rot_neg]
    simp [gth]

/-! ## 5. The jet shift is a background shift `A ↦ A + g ⊗ e₀` -/

noncomputable def sh (g : Fin 4 → ℝ) (a : Fields) (da : Jets) : Jets := fun i j => da i j + g i • bracket KWMTheta307.e0 (a j)

section shift

variable (g : Fin 4 → ℝ) (A P a b : Fields) (da db : Jets)

theorem cov_sh (i j : Fin 4) : cov A a (sh g a da) i j = cov (fun l => A l + g l • KWMTheta307.e0) a da i j := by
  simp only [cov, sh, KWWDZ269.br_add_left, KWWDZ269.br_smul_left]; abel
theorem shC (i j : Fin 4) :
    linearC A P a b (sh g a da) i j = linearC (fun l => A l + g l • KWMTheta307.e0) P a b da i j := by
  simp only [linearC, cov_sh]
theorem shB (i j : Fin 4) :
    linearB A P a b (sh g b db) i j = linearB (fun l => A l + g l • KWMTheta307.e0) P a b db i j := by
  simp only [linearB, cov_sh]
theorem shQ (i j : Fin 4) :
    linearQ A P a b (sh g a da) (sh g b db) i j = linearQ (fun l => A l + g l • KWMTheta307.e0) P a b da db i j := by
  have hB : linearB A P a b (sh g b db) = linearB (fun l => A l + g l • KWMTheta307.e0) P a b db :=
    funext fun k => funext fun l => shB g A P a b db k l
  unfold linearQ; rw [shC, hB]
theorem shG : linearG A P a b (sh g b db) = linearG (fun l => A l + g l • KWMTheta307.e0) P a b db := by
  simp only [linearG, cov_sh]
theorem shS : gaugeS A P a b (sh g a da) = gaugeS (fun l => A l + g l • KWMTheta307.e0) P a b da := by
  simp only [gaugeS, cov_sh]

theorem shRows :
    KWPrincipalSymbol.orderedRows A P a b (sh g a da) (sh g b db) =
      KWPrincipalSymbol.orderedRows (fun l => A l + g l • KWMTheta307.e0) P a b da db := by
  funext r
  fin_cases r
  exacts [shQ g A P a b da db 0 1, shQ g A P a b da db 0 2, shQ g A P a b da db 0 3,
    shQ g A P a b da db 1 2, shQ g A P a b da db 1 3, shQ g A P a b da db 2 3,
    shG g A P a b db, shS g A P a b da]

end shift

/-! ## 6. `ZeroN` for `Mth` (card (c)) -/

/-- **ZeroN for the rotated multiplier**, every `d, D, dD`, every everywhere-differentiable `θ`, `g := gth θ`. -/
theorem ZeroN_Mth (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (hθ : ∀ z, DifferentiableAt ℝ θ z) :
    KWEnergyStepC3WDNorm265.ZeroN d D dD θ (KWMTheta307.Mth d θ (gth θ)) := by
  intro w hw z _
  have hdiff : Differentiable ℝ (KWA3SliceCore.sliceValue w) := hw.1.differentiable (by simp)
  have h1 : ∀ i m, Differentiable ℝ (fun q => w.1 q i m) := fun i m =>
    differentiable_pi.1 (differentiable_pi.1 hdiff.fst i) m
  have h2 : ∀ i m, Differentiable ℝ (fun q => w.2 q i m) := fun i m =>
    differentiable_pi.1 (differentiable_pi.1 hdiff.snd i) m
  funext r
  have hY : KWLeafO112.H0Rows w z = KWPrincipalSymbol.orderedRows (KWLeafO112.frozenA z) (KWLeafO112.frozenPhi z)
      (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) :=
    KWWDZ269.rowsWith_eq KWLeafO112.frozenA KWLeafO112.frozenPhi w z
  have step : KWEnergyStepC3WDNorm265.WDn d θ w z r =
      KWLeafO112.rotT (θ z) (KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows
        ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
        ((KWLeafO112.gaugeInv (fun z => -θ z) w).1 z) ((KWLeafO112.gaugeInv (fun z => -θ z) w).2 z)
        (sliceJets (KWLeafO112.gaugeInv (fun z => -θ z) w).1 z)
        (sliceJets (KWLeafO112.gaugeInv (fun z => -θ z) w).2 z)) r) -
      KWA3StaticTimeSplit.normalize (KWLeafO112.H0Rows w z) r := rfl
  have eA : rF (θ z) ((staticSliceBackground d).1 z) = (staticSliceBackground d).1 z :=
    funext fun l => rot_Ad d (θ z) z l
  have e1 : rF (θ z) ((KWLeafO112.gaugeInv (fun z => -θ z) w).1 z) = w.1 z :=
    funext fun i => rot_rot_neg (θ z) (w.1 z i)
  have e2 : rF (θ z) ((KWLeafO112.gaugeInv (fun z => -θ z) w).2 z) = w.2 z :=
    funext fun i => rot_rot_neg (θ z) (w.2 z i)
  have j1 : rJ (θ z) (sliceJets (KWLeafO112.gaugeInv (fun z => -θ z) w).1 z) =
      sh (gth θ z) (w.1 z) (sliceJets w.1 z) :=
    funext fun l => funext fun i => jets_rot θ hθ w.1 h1 z l i
  have j2 : rJ (θ z) (sliceJets (KWLeafO112.gaugeInv (fun z => -θ z) w).2 z) =
      sh (gth θ z) (w.2 z) (sliceJets w.2 z) :=
    funext fun l => funext fun i => jets_rot θ hθ w.2 h2 z l i
  rw [step, hY, rot_normalize, rotRows, eA, e1, e2, j1, j2, shRows, ← Pi.sub_apply,
    ← KWWDZ269.normalize_sub, KWWDZ269.orderedRows_bg_diff]
  rfl

/-- `ContDiff` form (card statement (a)). -/
theorem ZeroN_Mth_of_contDiff (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    KWEnergyStepC3WDNorm265.ZeroN d D dD θ (KWMTheta307.Mth d θ (gth θ)) :=
  ZeroN_Mth d D dD θ (fun z => (hθ.differentiable (by simp)) z)

/-- Consumer-facing form: `HTheta D dD θ L` (AOTyped253.lean:68-70; the 295 `θ_D` instance) gives the
first conjunct of the 307 `AOSplitTheta` binder with `g := gth θ`. -/
theorem ZeroN_Mth_of_HTheta (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD L : ℝ)
    (θ : SpatialPoint → ℝ) (hT : KWEnergyStepC3AOTyped253.HTheta D dD θ L) :
    KWEnergyStepC3WDNorm265.ZeroN d D dD θ (KWMTheta307.Mth d θ (gth θ)) :=
  ZeroN_Mth_of_contDiff d D dD θ hT.2.2.1

end KWZeroNMth341
