import S8Lean297

/-!
# Job energy-stepc3-h2-model-lean-315 (ENERGY-STEPC3-H2-MODEL-Lean): the model operator `H_2`

(a) `H2` is the pinned slot map `(U, Pr, Pi) ↦ (connection U, higgs U Pr Pi)` (the constructors of
`KWTargetApproximation.staticBackground`, i.e. 084 PROOF (S)) evaluated at `U_2 = log(y(|z|^2 + 4y^2/3))`,
`P_2 = z^2` (`Pr2 = x^2 - w^2`, `Pi2 = 2xw`), fed to the same operator `slotOp` that defines `Hpt d`
(`Hpt_eq_slotOp` is `rfl`).
(b) `Hpt d v z - H2 v z = mult (dA d z) (dP d z) (v.1 z, v.2 z)`, `mult dA dP` linear in the fiber value and with
zero jets: the jets enter `orderedRows` without the background (`cov A a da = da + [A, a]`), so they cancel.
(c) MW Proposition 4.3 is a named Prop on this `H2` (E-model bound), not an existential.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315

open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3StaticSlices MeasureTheory

/-- The pinned background slot map (084 PROOF (S)): the two constructors of `staticBackground`. -/
def slotBackground (U Pr Pi : KWStaticKWDerivatives.Point → ℝ) : KWTargetPerturbation.Correction :=
  (KWStaticKWReconstruction.connection U, KWStaticKWReconstruction.higgs U Pr Pi)

theorem staticBackground_eq_slot (d : KWTargetApproximation.Data) :
    KWTargetApproximation.staticBackground d =
      slotBackground (KWTargetApproximation.U d) (KWTargetApproximation.Pr d) (KWTargetApproximation.Pi d) := rfl

/-- The slice (time-0) background of a slot triple. -/
def sliceBg (U Pr Pi : KWStaticKWDerivatives.Point → ℝ) : SliceCorrection :=
  restrictCorrection (slotBackground U Pr Pi) 0

/-- The operator of `Hpt` on an arbitrary slice background `bg` (011 eq. (1)/(4) row map). -/
def slotOp (bg : SliceCorrection) (v : SliceCorrection) (z : SpatialPoint) : KWA3OutputL2.OutputValue :=
  KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize
    (orderedRows (bg.1 z) (bg.2 z) (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z)))

/-- The actual operator is `slotOp` at the actual slot background (definitional). -/
theorem Hpt_eq_slotOp (d : KWTargetApproximation.Data) :
    KWE3HExt146.Hpt d = slotOp (sliceBg (KWTargetApproximation.U d) (KWTargetApproximation.Pr d)
      (KWTargetApproximation.Pi d)) := rfl

/-- `U_2 = log(y(x^2 + w^2 + (4/3) y^2))` on `Point` (coordinates `x = p 1, w = p 2, y = p 3`, as `spatialPoint`). -/
def U2 (p : KWStaticKWDerivatives.Point) : ℝ :=
  Real.log (p 3 * (p 1 ^ 2 + p 2 ^ 2 + 4 / 3 * p 3 ^ 2))

/-- `Re z^2`, `Im z^2` with `z = x + i w`. -/
def Pr2 (p : KWStaticKWDerivatives.Point) : ℝ := p 1 ^ 2 - p 2 ^ 2
def Pi2 (p : KWStaticKWDerivatives.Point) : ℝ := 2 * p 1 * p 2

/-- Slice background `(A_2, Φ_2)` of the charge-two model. -/
def bg2 : SliceCorrection := sliceBg U2 Pr2 Pi2

/-- **(a) The model operator `H_2`.** -/
def H2 (v : SliceCorrection) (z : SpatialPoint) : KWA3OutputL2.OutputValue := slotOp bg2 v z

/-- Background differences `δA = A_P - A_2`, `δΦ = Φ_P - Φ_2` at a slice point. -/
def dA (d : KWTargetApproximation.Data) (z : SpatialPoint) : Fields :=
  (sliceBg (KWTargetApproximation.U d) (KWTargetApproximation.Pr d) (KWTargetApproximation.Pi d)).1 z - bg2.1 z
def dP (d : KWTargetApproximation.Data) (z : SpatialPoint) : Fields :=
  (sliceBg (KWTargetApproximation.U d) (KWTargetApproximation.Pr d) (KWTargetApproximation.Pi d)).2 z - bg2.2 z

/-- The zeroth-order multiplier `M(δA, δΦ)` on a fiber value `w = (a, b)`: the row map with zero jets. -/
def mult (A P : Fields) (w : Fields × Fields) : KWA3OutputL2.OutputValue :=
  KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize (orderedRows A P w.1 w.2 0 0))

theorem bracket_sub_left (a a' b : Vec) : bracket (a - a') b = bracket a b - bracket a' b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem bracket_sub_right (a b b' : Vec) : bracket a (b - b') = bracket a b - bracket a b' := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem hodge_sub (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge B i j - hodge B' i j = hodge (B - B') i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel

theorem linearB_sub (A P A' P' a b : Fields) (db : Jets) :
    linearB A P a b db - linearB A' P' a b db = linearB (A - A') (P - P') a b 0 := by
  funext i j
  simp only [linearB, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]; abel

theorem linearC_sub (A P A' P' a b : Fields) (da : Jets) (i j : Fin 4) :
    linearC A P a b da i j - linearC A' P' a b da i j = linearC (A - A') (P - P') a b 0 i j := by
  simp only [linearC, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]; abel

theorem linearQ_sub (A P A' P' a b : Fields) (da db : Jets) (i j : Fin 4) :
    linearQ A P a b da db i j - linearQ A' P' a b da db i j = linearQ (A - A') (P - P') a b 0 0 i j := by
  simp only [linearQ]
  rw [← linearC_sub A P A' P' a b da i j, ← linearB_sub A P A' P' a b db, ← hodge_sub]; abel

theorem linearG_sub (A P A' P' a b : Fields) (db : Jets) :
    linearG A P a b db - linearG A' P' a b db = linearG (A - A') (P - P') a b 0 := by
  simp only [linearG, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]; abel

theorem gaugeS_sub (A P A' P' a b : Fields) (da : Jets) :
    gaugeS A P a b da - gaugeS A' P' a b da = gaugeS (A - A') (P - P') a b 0 := by
  simp only [gaugeS, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]; abel

/-- Background-difference identity for the row map: the jets cancel. -/
theorem orderedRows_sub_bg (A P A' P' a b : Fields) (da db : Jets) :
    orderedRows A P a b da db - orderedRows A' P' a b da db = orderedRows (A - A') (P - P') a b 0 0 := by
  simp only [orderedRows, Matrix.cons_sub_cons, Matrix.empty_sub_empty, linearQ_sub, linearG_sub, gaugeS_sub]

theorem orderedRows_add_fib (A P a b a' b' : Fields) :
    orderedRows A P (a + a') (b + b') 0 0 = orderedRows A P a b 0 0 + orderedRows A P a' b' 0 0 := by
  simpa only [add_zero] using KWE3HExt146.orderedRows_add A P a b a' b' 0 0 0 0

theorem orderedRows_smul_fib (A P a b : Fields) (c : ℝ) :
    orderedRows A P (c • a) (c • b) 0 0 = c • orderedRows A P a b 0 0 := by
  simpa only [smul_zero] using KWE3HExt146.orderedRows_smul A P a b 0 0 c

theorem normalize_sub (r r' : KWAlignedAugmentedSource.Value) :
    KWA3StaticTimeSplit.normalize (r - r') = KWA3StaticTimeSplit.normalize r - KWA3StaticTimeSplit.normalize r' := by
  funext k m
  fin_cases k <;> simp [KWA3StaticTimeSplit.normalize] <;> ring

theorem normalize_add (r r' : KWAlignedAugmentedSource.Value) :
    KWA3StaticTimeSplit.normalize (r + r') = KWA3StaticTimeSplit.normalize r + KWA3StaticTimeSplit.normalize r' := by
  funext k m
  fin_cases k <;> simp [KWA3StaticTimeSplit.normalize] <;> ring

theorem normalize_smul (c : ℝ) (r : KWAlignedAugmentedSource.Value) :
    KWA3StaticTimeSplit.normalize (c • r) = c • KWA3StaticTimeSplit.normalize r := by
  funext k m
  fin_cases k <;> simp [KWA3StaticTimeSplit.normalize]

theorem pack_sub (r r' : KWAlignedAugmentedSource.Value) :
    KWA3OutputL2.pack (r - r') = KWA3OutputL2.pack r - KWA3OutputL2.pack r' := rfl
theorem pack_add (r r' : KWAlignedAugmentedSource.Value) :
    KWA3OutputL2.pack (r + r') = KWA3OutputL2.pack r + KWA3OutputL2.pack r' := rfl
theorem pack_smul (c : ℝ) (r : KWAlignedAugmentedSource.Value) :
    KWA3OutputL2.pack (c • r) = c • KWA3OutputL2.pack r := rfl

/-- `M(δA, δΦ)` as a linear fiber map. -/
def multL (A P : Fields) : (Fields × Fields) →ₗ[ℝ] KWA3OutputL2.OutputValue where
  toFun := mult A P
  map_add' w w' := by
    simp only [mult, Prod.fst_add, Prod.snd_add, orderedRows_add_fib, normalize_add, pack_add]
  map_smul' c w := by
    simp only [mult, Prod.smul_fst, Prod.smul_snd, orderedRows_smul_fib, normalize_smul, pack_smul,
      RingHom.id_apply]

/-- **(b) A_E algebra, pointwise.** `Hpt d - H_2 = M(δA, δΦ)` with no derivative part. -/
theorem Hpt_sub_H2 (d : KWTargetApproximation.Data) (v : SliceCorrection) (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z - H2 v z = multL (dA d z) (dP d z) (v.1 z, v.2 z) := by
  show slotOp _ v z - slotOp bg2 v z = mult _ _ _
  simp only [slotOp, mult, dA, dP]
  rw [← pack_sub, ← normalize_sub, orderedRows_sub_bg]
  rfl

/-- **(b) A_E algebra, card form.** A zeroth-order multiplier `M : point → linear fiber map`, independent of `v`. -/
theorem AE_multiplier (d : KWTargetApproximation.Data) :
    ∃ M : SpatialPoint → (Fields × Fields) →ₗ[ℝ] KWA3OutputL2.OutputValue,
      (∀ z, M z = multL (dA d z) (dP d z)) ∧
      ∀ (v : SliceCorrection) (z : SpatialPoint), (KWE3HExt146.Hpt d v - H2 v) z = M z (v.1 z, v.2 z) :=
  ⟨fun z => multL (dA d z) (dP d z), fun _ => rfl, fun v z => Hpt_sub_H2 d v z⟩

/-- `M(0, 0) = 0`. -/
theorem mult_zero_bg (w : Fields × Fields) : mult 0 0 w = 0 := by
  have h := orderedRows_sub_bg 0 0 0 0 w.1 w.2 0 0
  simp only [sub_self] at h
  have h2 := normalize_sub 0 0
  rw [sub_self, sub_self] at h2
  have h3 := pack_sub 0 0
  rw [sub_self, sub_self] at h3
  simp only [mult, ← h, h2, h3]

/-! ## Euclidean norms for the C_alg bound (084 PROOF conventions: `|A| = (Σ_i |A_i|^2)^{1/2}`, no sup norm) -/

/-- Euclidean norm on `Fields = Fin 4 → R^3`. -/
def fnorm (x : Fields) : ℝ := Real.sqrt (∑ i, ∑ k, x i k ^ 2)

/-- Euclidean norm on the fiber `R^24 = Fields × Fields`. -/
def wnorm (w : Fields × Fields) : ℝ := Real.sqrt (∑ i, ∑ k, w.1 i k ^ 2 + ∑ i, ∑ k, w.2 i k ^ 2)

/-- **C_alg bound as a named Prop** (084 E-I3): `|M(δA, δΦ) w| ≤ C (|δA| + |δΦ|) |w|` (operator norm on `R^24`). -/
def CalgBound (C : ℝ) : Prop :=
  ∀ (A P : Fields) (w : Fields × Fields), ‖mult A P w‖ ≤ C * (fnorm A + fnorm P) * wnorm w

/-! ## (c) MW Proposition 4.3 as a named Prop on the typed `H2` (084 E-model, literature import) -/

/-- The E3 norm on core fields is the 121 `coreElement` norm (as in S8Concl). **MW 4.3 (E-model)**: a constant `C2`
with `‖w‖_E3 ≤ C2 ‖H_2 w‖_2` for every core field with `H_2 w ∈ L²` (unweighted, all of the slice). -/
def MW43 (C2 : ℝ) : Prop :=
  0 ≤ C2 ∧ ∀ (v : SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (H2 v) 2 KWA3SliceMeasure.spatialMeasure),
      ‖KWE3JetCarrier121.coreElement v hv‖ ≤ C2 * ‖hm2.toLp (H2 v)‖

end KWEnergyStepC3H2Model315
