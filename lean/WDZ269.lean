import Join265
import S5Lean240

/-!
# Job 269 (ENERGY-STEPC3-WDNORM-Lean, attempt 2): `ZeroN` row by row

* slot identification (`partialA`/`aAt` = `sliceJets`/value slot), compiled by `rfl`;
* eight single-row lemmas `rowsWith A Phi w z r = orderedRows (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets ..) (sliceJets ..) r`
  (q01,q02,q03,q12,q13,q23,g,S), `bracket`/`hodge` locally irreducible, assembled over `Fin 8`;
* jet split: `orderedRows A P a b da db = orderedRows A P a b 0 0 + orderedRows 0 0 0 0 da db`;
* the multiplier `M0 d z` built from the bracket difference `(A_d - 0, Phi_d - frozenPhi)`, linear in `sliceValue w z`;
* `ZeroN0`: `KWEnergyStepC3WDNorm265.ZeroN d D dD (fun _ => 0) (M0 d)` for every `d`, `D`, `dD`;
* consumer: `AOTyped d` from `HTheta` at `θ = 0` and `MultBound` of `M0 d` through the accepted `AOTyped_of_Z`.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWWDZ269

open KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation

/-! ## 0. `bracket` / `hodge` facts, proved before they are made irreducible -/

theorem br_zero_left (v : Vec) : bracket 0 v = 0 := by
  funext k; fin_cases k <;> simp [bracket]
theorem br_zero_right (v : Vec) : bracket v 0 = 0 := by
  funext k; fin_cases k <;> simp [bracket]
theorem br_add_left (a a' b : Vec) : bracket (a + a') b = bracket a b + bracket a' b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem br_add_right (a b b' : Vec) : bracket a (b + b') = bracket a b + bracket a b' := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem br_smul_left (c : ℝ) (a b : Vec) : bracket (c • a) b = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem br_smul_right (c : ℝ) (a b : Vec) : bracket a (c • b) = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem hodge_add (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (B + B') i j = hodge B i j + hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel
theorem hodge_smul (c : ℝ) (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (c • B) i j = c • hodge B i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge]

theorem h01 (B : Fin 4 → Fin 4 → Vec) : hodge B 0 1 = B 2 3 := rfl
theorem h02 (B : Fin 4 → Fin 4 → Vec) : hodge B 0 2 = -B 1 3 := rfl
theorem h03 (B : Fin 4 → Fin 4 → Vec) : hodge B 0 3 = B 1 2 := rfl
theorem h12 (B : Fin 4 → Fin 4 → Vec) : hodge B 1 2 = B 0 3 := rfl
theorem h13 (B : Fin 4 → Fin 4 → Vec) : hodge B 1 3 = -B 0 2 := rfl
theorem h23 (B : Fin 4 → Fin 4 → Vec) : hodge B 2 3 = B 0 1 := rfl

attribute [local irreducible] KWStaticKWAlgebra.bracket KWStaticKWAlgebra.hodge

/-! ## 1. Slot identification (review 265 D2), compiled -/

theorem aAt_eq (w : SliceCorrection) (z : SpatialPoint) (l : Fin 4) :
    KWAngularOperator.aAt w z l = w.1 z l := rfl
theorem bAt_eq (w : SliceCorrection) (z : SpatialPoint) (l : Fin 4) :
    KWAngularOperator.bAt w z l = w.2 z l := rfl
theorem partialA_eq (w : SliceCorrection) (z : SpatialPoint) (l i : Fin 4) :
    KWAngularOperator.partialA w z l i = sliceJets w.1 z i l := by
  fin_cases i <;> rfl
theorem partialB_eq (w : SliceCorrection) (z : SpatialPoint) (l i : Fin 4) :
    KWAngularOperator.partialB w z l i = sliceJets w.2 z i l := by
  fin_cases i <;> rfl

/-! ## 2. Eight single-row lemmas at θ = 0 -/

section rows

variable (A Phi : SpatialPoint → Fin 4 → Fin 3 → ℝ) (w : SliceCorrection) (z : SpatialPoint)

theorem covAW_eq (i l : Fin 4) :
    KWLeafO112.covAW A w z i l = cov (A z) (w.1 z) (sliceJets w.1 z) i l := by
  unfold KWLeafO112.covAW cov; rw [partialA_eq, aAt_eq]
theorem covBW_eq (i l : Fin 4) :
    KWLeafO112.covBW A w z i l = cov (A z) (w.2 z) (sliceJets w.2 z) i l := by
  unfold KWLeafO112.covBW cov; rw [partialB_eq, bAt_eq]
theorem rowCW_eq (i j : Fin 4) :
    KWLeafO112.rowCW A Phi w z i j = linearC (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) i j := by
  unfold KWLeafO112.rowCW linearC; rw [covAW_eq, covAW_eq, bAt_eq, bAt_eq]
theorem rowBW_eq (i j : Fin 4) :
    KWLeafO112.rowBW A Phi w z i j = linearB (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.2 z) i j := by
  unfold KWLeafO112.rowBW linearB; rw [covBW_eq, covBW_eq, aAt_eq, aAt_eq]

/-- Shorthand for the aligned right-hand side. -/
abbrev OR : Fin 8 → Vec :=
  KWPrincipalSymbol.orderedRows (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z)

theorem row_q01 : KWLeafO112.rowsWith A Phi w z 0 = OR A Phi w z 0 := by
  show KWLeafO112.rowCW A Phi w z 0 1 + KWLeafO112.rowBW A Phi w z 2 3 =
    linearQ (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) 0 1
  rw [rowCW_eq, rowBW_eq, linearQ, h01]
theorem row_q02 : KWLeafO112.rowsWith A Phi w z 1 = OR A Phi w z 1 := by
  show KWLeafO112.rowCW A Phi w z 0 2 - KWLeafO112.rowBW A Phi w z 1 3 =
    linearQ (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) 0 2
  rw [rowCW_eq, rowBW_eq, linearQ, h02]; exact sub_eq_add_neg _ _
theorem row_q03 : KWLeafO112.rowsWith A Phi w z 2 = OR A Phi w z 2 := by
  show KWLeafO112.rowCW A Phi w z 0 3 + KWLeafO112.rowBW A Phi w z 1 2 =
    linearQ (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) 0 3
  rw [rowCW_eq, rowBW_eq, linearQ, h03]
theorem row_q12 : KWLeafO112.rowsWith A Phi w z 3 = OR A Phi w z 3 := by
  show KWLeafO112.rowCW A Phi w z 1 2 + KWLeafO112.rowBW A Phi w z 0 3 =
    linearQ (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) 1 2
  rw [rowCW_eq, rowBW_eq, linearQ, h12]
theorem row_q13 : KWLeafO112.rowsWith A Phi w z 4 = OR A Phi w z 4 := by
  show KWLeafO112.rowCW A Phi w z 1 3 - KWLeafO112.rowBW A Phi w z 0 2 =
    linearQ (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) 1 3
  rw [rowCW_eq, rowBW_eq, linearQ, h13]; exact sub_eq_add_neg _ _
theorem row_q23 : KWLeafO112.rowsWith A Phi w z 5 = OR A Phi w z 5 := by
  show KWLeafO112.rowCW A Phi w z 2 3 + KWLeafO112.rowBW A Phi w z 0 1 =
    linearQ (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) 2 3
  rw [rowCW_eq, rowBW_eq, linearQ, h23]
theorem row_g : KWLeafO112.rowsWith A Phi w z 6 = OR A Phi w z 6 := by
  show KWLeafO112.rowGW A Phi w z = linearG (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.2 z)
  funext k
  simp only [KWLeafO112.rowGW, linearG, Fin.sum_univ_four, covBW_eq, aAt_eq, Pi.neg_apply, Pi.add_apply]
theorem row_S : KWLeafO112.rowsWith A Phi w z 7 = OR A Phi w z 7 := by
  show KWLeafO112.rowSW A Phi w z = gaugeS (A z) (Phi z) (w.1 z) (w.2 z) (sliceJets w.1 z)
  funext k
  simp only [KWLeafO112.rowSW, gaugeS, Fin.sum_univ_four, covAW_eq, bAt_eq, Pi.add_apply]

/-- Assembly over `Fin 8`. -/
theorem rowsWith_eq : KWLeafO112.rowsWith A Phi w z = OR A Phi w z := by
  funext r
  fin_cases r
  exacts [row_q01 A Phi w z, row_q02 A Phi w z, row_q03 A Phi w z, row_q12 A Phi w z,
    row_q13 A Phi w z, row_q23 A Phi w z, row_g A Phi w z, row_S A Phi w z]

end rows

/-! ## 3. Jet split and linearity in the value (bracket irreducible) -/

section split

variable (A P a b a' b' : Fields) (da db : Jets)

theorem linearC_split (i j : Fin 4) :
    linearC A P a b da i j = linearC A P a b 0 i j + linearC 0 0 0 0 da i j := by
  simp only [linearC, cov, Pi.zero_apply, zero_add, br_zero_left]; abel
theorem linearB_split (i j : Fin 4) :
    linearB A P a b db i j = linearB A P a b 0 i j + linearB 0 0 0 0 db i j := by
  simp only [linearB, cov, Pi.zero_apply, zero_add, br_zero_left]; abel
theorem linearQ_split (i j : Fin 4) :
    linearQ A P a b da db i j = linearQ A P a b 0 0 i j + linearQ 0 0 0 0 da db i j := by
  have hB : linearB A P a b db = linearB A P a b 0 + linearB 0 0 0 0 db :=
    funext fun k => funext fun l => linearB_split A P a b db k l
  unfold linearQ
  rw [linearC_split A P a b da, hB, hodge_add]; abel
theorem linearG_split :
    linearG A P a b db = linearG A P a b 0 + linearG 0 0 0 0 db := by
  simp only [linearG, cov, Pi.zero_apply, zero_add, br_zero_left]; abel
theorem gaugeS_split :
    gaugeS A P a b da = gaugeS A P a b 0 + gaugeS 0 0 0 0 da := by
  simp only [gaugeS, cov, Pi.zero_apply, zero_add, br_zero_left]; abel

theorem orderedRows_split :
    KWPrincipalSymbol.orderedRows A P a b da db =
      KWPrincipalSymbol.orderedRows A P a b 0 0 + KWPrincipalSymbol.orderedRows 0 0 0 0 da db := by
  funext r
  fin_cases r
  exacts [linearQ_split A P a b da db 0 1, linearQ_split A P a b da db 0 2, linearQ_split A P a b da db 0 3,
    linearQ_split A P a b da db 1 2, linearQ_split A P a b da db 1 3, linearQ_split A P a b da db 2 3,
    linearG_split A P a b db, gaugeS_split A P a b da]

/-- The background change is jet-free (review 265 RV2, now compiled). -/
theorem orderedRows_bg_diff (A' P' : Fields) :
    KWPrincipalSymbol.orderedRows A P a b da db - KWPrincipalSymbol.orderedRows A' P' a b da db =
      KWPrincipalSymbol.orderedRows A P a b 0 0 - KWPrincipalSymbol.orderedRows A' P' a b 0 0 := by
  rw [orderedRows_split A P a b da db, orderedRows_split A' P' a b da db]; abel

theorem linearC_add (i j : Fin 4) :
    linearC A P (a + a') (b + b') 0 i j = linearC A P a b 0 i j + linearC A P a' b' 0 i j := by
  simp only [linearC, cov, Pi.add_apply, Pi.zero_apply, zero_add, br_add_left, br_add_right]; abel
theorem linearB_add (i j : Fin 4) :
    linearB A P (a + a') (b + b') 0 i j = linearB A P a b 0 i j + linearB A P a' b' 0 i j := by
  simp only [linearB, cov, Pi.add_apply, Pi.zero_apply, zero_add, br_add_left, br_add_right]; abel
theorem linearQ_add (i j : Fin 4) :
    linearQ A P (a + a') (b + b') 0 0 i j = linearQ A P a b 0 0 i j + linearQ A P a' b' 0 0 i j := by
  have hB : linearB A P (a + a') (b + b') 0 = linearB A P a b 0 + linearB A P a' b' 0 :=
    funext fun k => funext fun l => linearB_add A P a b a' b' k l
  unfold linearQ
  rw [linearC_add, hB, hodge_add]; abel
theorem linearG_add :
    linearG A P (a + a') (b + b') 0 = linearG A P a b 0 + linearG A P a' b' 0 := by
  simp only [linearG, cov, Pi.add_apply, Pi.zero_apply, zero_add, br_add_left, br_add_right]; abel
theorem gaugeS_add :
    gaugeS A P (a + a') (b + b') 0 = gaugeS A P a b 0 + gaugeS A P a' b' 0 := by
  simp only [gaugeS, cov, Pi.add_apply, Pi.zero_apply, zero_add, br_add_left, br_add_right]; abel

theorem orderedRows_add :
    KWPrincipalSymbol.orderedRows A P (a + a') (b + b') 0 0 =
      KWPrincipalSymbol.orderedRows A P a b 0 0 + KWPrincipalSymbol.orderedRows A P a' b' 0 0 := by
  funext r
  fin_cases r
  exacts [linearQ_add A P a b a' b' 0 1, linearQ_add A P a b a' b' 0 2, linearQ_add A P a b a' b' 0 3,
    linearQ_add A P a b a' b' 1 2, linearQ_add A P a b a' b' 1 3, linearQ_add A P a b a' b' 2 3,
    linearG_add A P a b a' b', gaugeS_add A P a b a' b']

variable (c : ℝ)

theorem linearC_smul (i j : Fin 4) :
    linearC A P (c • a) (c • b) 0 i j = c • linearC A P a b 0 i j := by
  simp only [linearC, cov, Pi.smul_apply, Pi.zero_apply, zero_add, br_smul_left, br_smul_right, smul_sub]
theorem linearB_smul (i j : Fin 4) :
    linearB A P (c • a) (c • b) 0 i j = c • linearB A P a b 0 i j := by
  simp only [linearB, cov, Pi.smul_apply, Pi.zero_apply, zero_add, br_smul_left, br_smul_right, smul_sub,
    smul_add]
theorem linearQ_smul (i j : Fin 4) :
    linearQ A P (c • a) (c • b) 0 0 i j = c • linearQ A P a b 0 0 i j := by
  have hB : linearB A P (c • a) (c • b) 0 = c • linearB A P a b 0 :=
    funext fun k => funext fun l => linearB_smul A P a b c k l
  unfold linearQ
  rw [linearC_smul, hB, hodge_smul, smul_add]
theorem linearG_smul :
    linearG A P (c • a) (c • b) 0 = c • linearG A P a b 0 := by
  simp only [linearG, cov, Pi.smul_apply, Pi.zero_apply, zero_add, br_smul_left, br_smul_right, smul_add,
    smul_neg]
theorem gaugeS_smul :
    gaugeS A P (c • a) (c • b) 0 = c • gaugeS A P a b 0 := by
  simp only [gaugeS, cov, Pi.smul_apply, Pi.zero_apply, zero_add, br_smul_left, br_smul_right, smul_add]

theorem orderedRows_smul :
    KWPrincipalSymbol.orderedRows A P (c • a) (c • b) 0 0 = c • KWPrincipalSymbol.orderedRows A P a b 0 0 := by
  funext r
  fin_cases r
  exacts [linearQ_smul A P a b c 0 1, linearQ_smul A P a b c 0 2, linearQ_smul A P a b c 0 3,
    linearQ_smul A P a b c 1 2, linearQ_smul A P a b c 1 3, linearQ_smul A P a b c 2 3,
    linearG_smul A P a b c, gaugeS_smul A P a b c]

end split

/-! ## 4. `normalize` is linear; the multiplier -/

theorem normalize_sub (x y : Fin 8 → Fin 3 → ℝ) :
    KWA3StaticTimeSplit.normalize (x - y) = KWA3StaticTimeSplit.normalize x - KWA3StaticTimeSplit.normalize y := by
  rw [KWEnergyStepC3WDNorm265.normalize_rows, KWEnergyStepC3WDNorm265.normalize_rows,
    KWEnergyStepC3WDNorm265.normalize_rows]
  funext r k; fin_cases r <;> simp <;> ring
theorem normalize_add (x y : Fin 8 → Fin 3 → ℝ) :
    KWA3StaticTimeSplit.normalize (x + y) = KWA3StaticTimeSplit.normalize x + KWA3StaticTimeSplit.normalize y := by
  rw [KWEnergyStepC3WDNorm265.normalize_rows, KWEnergyStepC3WDNorm265.normalize_rows,
    KWEnergyStepC3WDNorm265.normalize_rows]
  funext r k; fin_cases r <;> simp <;> ring
theorem normalize_smul (c : ℝ) (x : Fin 8 → Fin 3 → ℝ) :
    KWA3StaticTimeSplit.normalize (c • x) = c • KWA3StaticTimeSplit.normalize x := by
  rw [KWEnergyStepC3WDNorm265.normalize_rows, KWEnergyStepC3WDNorm265.normalize_rows]
  funext r k; fin_cases r <;> simp

/-- Bracket-difference multiplier: `normalize (orderedRows A P x 0 0 - orderedRows A' P' x 0 0)`, linear in `x`. -/
def Mlin (A P A' P' : Fields) : (Fields × Fields) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ) where
  toFun x := KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P x.1 x.2 0 0 - KWPrincipalSymbol.orderedRows A' P' x.1 x.2 0 0)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, orderedRows_add, ← normalize_add]
    congr 1; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, orderedRows_smul, RingHom.id_apply, ← smul_sub, normalize_smul]

/-- `M0 d z`: background `(A_d, Φ_d)` at `z` against the frozen `(0, frozenPhi)`. -/
def M0 (d : KWTargetApproximation.Data) (z : SpatialPoint) : (Fields × Fields) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ) :=
  Mlin ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
    (KWLeafO112.frozenA z) (KWLeafO112.frozenPhi z)

/-! ## 5. `ZeroN` at θ = 0 -/

theorem rotT_zero (u : Fin 3 → ℝ) : KWLeafO112.rotT 0 u = u := by
  funext k; fin_cases k <;> simp [KWLeafO112.rotT]

theorem gaugeInv_zero (w : SliceCorrection) : KWLeafO112.gaugeInv (fun _ => 0) w = w := by
  simp only [KWLeafO112.gaugeInv, rotT_zero]

theorem WDn_zero (d : KWTargetApproximation.Data) (w : SliceCorrection) (z : SpatialPoint) (r : Fin 8) (k : Fin 3) :
    KWEnergyStepC3WDNorm265.WDn d (fun _ => 0) w z r k =
      KWE3HExt146.Hpt d w z (r, k) - KWA3StaticTimeSplit.normalize (KWLeafO112.H0Rows w z) r k := by
  simp only [KWEnergyStepC3WDNorm265.WDn, neg_zero, gaugeInv_zero, KWEnergyStepC3AOTyped253.rotOut, rotT_zero]

/-- **ZeroN at θ = 0** (statement (1), all `d`; no `ValidData`/`ScalarData` guard needed). -/
theorem ZeroN0 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) :
    KWEnergyStepC3WDNorm265.ZeroN d D dD (fun _ => 0) (M0 d) := by
  intro w _ z _
  funext r k
  have hY : KWLeafO112.H0Rows w z = KWPrincipalSymbol.orderedRows (KWLeafO112.frozenA z) (KWLeafO112.frozenPhi z)
      (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z) :=
    rowsWith_eq KWLeafO112.frozenA KWLeafO112.frozenPhi w z
  have hX : KWE3HExt146.Hpt d w z (r, k) = KWA3StaticTimeSplit.normalize
      (KWPrincipalSymbol.orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
        (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z)) r k := rfl
  rw [WDn_zero, hX, hY]
  have hs := congrFun (congrFun (normalize_sub
    (KWPrincipalSymbol.orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
        (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z))
    (KWPrincipalSymbol.orderedRows (KWLeafO112.frozenA z) (KWLeafO112.frozenPhi z)
      (w.1 z) (w.2 z) (sliceJets w.1 z) (sliceJets w.2 z))) r) k
  simp only [Pi.sub_apply] at hs
  rw [← hs, orderedRows_bg_diff]
  rfl

/-! ## 6. Consumer: the accepted `AOTyped_of_Z` at θ = 0 -/

/-- Remaining clauses at θ = 0: per D1 disk, `HTheta` for the zero phase and `MultBound` for `M0 d`.
Binder guard: none (holds for every `d`; the 245 consumer adds `ValidData d`, `ScalarData d`). -/
def AOSplit0 (d : KWTargetApproximation.Data) : Prop :=
  ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
    ∃ (dD L c : ℝ), KWEnergyStepC3AOTyped253.HTheta D dD (fun _ => 0) L ∧ 0 ≤ c ∧
      2 * Real.sqrt 5 * c ≤ 1 ∧ KWEnergyStepC3WDNorm265.MultBound D dD c (M0 d)

theorem AOSplitZ_of_0 (d : KWTargetApproximation.Data) (h : AOSplit0 d) :
    KWEnergyStepC3WDNorm265.AOSplitZ d := by
  intro D hD
  obtain ⟨dD, L, c, hθ, hc0, hc, hB⟩ := h D hD
  exact ⟨dD, fun _ => 0, L, c, M0 d, hθ, hc0, hc, ZeroN0 d D dD, hB⟩

/-- **Exported**: `AOTyped d` from `HTheta` (θ = 0) and `MultBound (M0 d)` alone. -/
theorem AOTyped_of_0 (d : KWTargetApproximation.Data) (h : AOSplit0 d) :
    KWEnergyStepC3S11Lean245.AOTyped d :=
  KWEnergyStepC3WDNorm265.AOTyped_of_Z d (AOSplitZ_of_0 d h)

/-- Smooth-θ step, stated exactly (named Prop; guard: `HTheta`, i.e. `ContDiff θ` and the slope bound). -/
def ZeroNsmooth (d : KWTargetApproximation.Data) : Prop :=
  ∀ (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ) (L : ℝ),
    KWEnergyStepC3AOTyped253.HTheta D dD θ L → ∃ M, KWEnergyStepC3WDNorm265.ZeroN d D dD θ M

theorem ZeroNsmooth_zero_instance (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD L : ℝ) :
    ∃ M, KWEnergyStepC3WDNorm265.ZeroN d D dD (fun _ => 0) M := ⟨M0 d, ZeroN0 d D dD⟩

end KWWDZ269

#check @KWWDZ269.ZeroN0
#check @KWWDZ269.AOTyped_of_0
#check @KWWDZ269.ZeroNsmooth
#print axioms KWWDZ269.rowsWith_eq
#print axioms KWWDZ269.orderedRows_bg_diff
#print axioms KWWDZ269.ZeroN0
#print axioms KWWDZ269.AOTyped_of_0
