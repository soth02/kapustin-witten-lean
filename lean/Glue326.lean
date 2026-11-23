import Join308

/-!
# Job energy-stepc3-glue-lean-326 (ENERGY-STEPC3-GLUE-Lean): 287 `GlueAnalytic` split into four clauses

`GlueAnalytic` (Seam287.lean:73) is split into four named clause Props with an `rfl` row (`glueAnalytic_split`).
Proved for every admissible partition (the `GlueAll` binders, Join308.lean:24): every cut piece is a
`SliceCore` field (`sliceCore_cutoffMul`), clause 3 (restriction monotonicity, from `|χ| ≤ 1` on `spatialH`)
and clause 4 (support).  Clauses 1 (E3 norm) and 2 (`Hpt` of a piece in L² and its bound) are the named
residual `GlueEnergy`; `glueAll_of_glueEnergy` and `seamG_s7` consume it in place of `GlueAll`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3Glue326

open scoped ContDiff
open KWEnergyStepC3S12Seam287 (P_knot P_int P_end GlueAnalytic phi seamR seamR_nonneg seamR_pos)
open KWEnergyStepC3S11Lean245 (P_ordStar)
open KWEnergyStepC3S7Lean246 (clX S7 S7Concl)
open KWEnergyStepC3S12Cover308 (GlueAll)

abbrev SP := KWA3StaticSlices.SpatialPoint

/-- The five `GlueAll` hypotheses on a partition (Join308.lean:26-30), bundled. -/
def Adm (R : ℝ) {N : ℕ} (χinf : SP → ℝ) (χ : Fin N → SP → ℝ) : Prop :=
  ContDiff ℝ ∞ χinf ∧ (∀ j, ContDiff ℝ ∞ (χ j)) ∧
    (∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) ∧
    tsupport (KWEnergyStepC3S5Lean240.spatialGrad χinf) ⊆ KWE3RestrictK147Rev.KsetE R ∧
    (∀ j, tsupport (KWEnergyStepC3S5Lean240.spatialGrad (χ j)) ⊆ KWE3RestrictK147Rev.KsetE R)

/-- Clause 1 (E3 norm of `v` by the pieces plus the compact term). -/
def Clause1 (R : ℝ) (hR : 0 ≤ R) {N : ℕ} (χinf : SP → ℝ) (χ : Fin N → SP → ℝ) (Lc : ℝ)
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hw : ∀ i, KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) : Prop :=
  ‖KWE3JetCarrier121.coreElement v hv‖ ≤
    (∑ i, ‖KWE3JetCarrier121.coreElement _ (hw i)‖) +
      Lc * ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖

/-- Clause 2 (`Hpt` of a piece by `Hpt v` plus the compact term). -/
def Clause2 (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ} (χinf : SP → ℝ)
    (χ : Fin N → SP → ℝ) (Lc : ℝ) (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure)
    (hmw : ∀ i, MeasureTheory.MemLp
      (KWE3HExt146.Hpt d (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) 2
      KWA3SliceMeasure.spatialMeasure) : Prop :=
  ∀ i, ‖(hmw i).toLp _‖ ≤ ‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
    Lc * ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖

/-- Clause 3 (the compact term does not grow under cutting). -/
def Clause3 (R : ℝ) (hR : 0 ≤ R) {N : ℕ} (χinf : SP → ℝ) (χ : Fin N → SP → ℝ)
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hw : ∀ i, KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) : Prop :=
  ∀ i, ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement _ (hw i))‖ ≤
    ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖

/-- Clause 4 (a piece lives in the support of its cutoff). -/
def Clause4 {N : ℕ} (χinf : SP → ℝ) (χ : Fin N → SP → ℝ) (v : KWA3StaticSlices.SliceCorrection) : Prop :=
  ∀ i, tsupport (KWA3SliceCore.sliceValue (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) ⊆
    tsupport (phi χinf χ i)

/-- `GlueAnalytic` assembled from the four clauses. -/
def GlueSplit (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    (χinf : SP → ℝ) (χ : Fin N → SP → ℝ) : Prop :=
  ∃ Lc : ℝ, 0 ≤ Lc ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      ∃ (hw : ∀ i, KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v))
        (hmw : ∀ i, MeasureTheory.MemLp
          (KWE3HExt146.Hpt d (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) 2
          KWA3SliceMeasure.spatialMeasure),
        Clause1 R hR χinf χ Lc v hv hw ∧ Clause2 d R hR χinf χ Lc v hv hm hmw ∧
          Clause3 R hR χinf χ v hv hw ∧ Clause4 χinf χ v

/-- **rfl row**: the split is the 287 definition (a definitional equality of Props, no proof content). -/
theorem glueAnalytic_split (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    (χinf : SP → ℝ) (χ : Fin N → SP → ℝ) : GlueAnalytic d R hR χinf χ = GlueSplit d R hR χinf χ := rfl

/-- **Binder match**: `GlueAll` is `∀` admissible partition, `GlueAnalytic`. -/
theorem glueAll_iff (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) :
    GlueAll d R hR ↔ ∀ (N : ℕ) (χinf : SP → ℝ) (χ : Fin N → SP → ℝ), Adm R χinf χ → GlueAnalytic d R hR χinf χ :=
  ⟨fun h N χinf χ ⟨h1, h2, h3, h4, h5⟩ => h N χinf χ h1 h2 h3 h4 h5,
    fun h N χinf χ h1 h2 h3 h4 h5 => h N χinf χ ⟨h1, h2, h3, h4, h5⟩⟩

/-- **s7 partition type = `GlueAll` binder**: every partition of the 246 `S7Concl` is admissible. -/
theorem adm_of_s7Concl (R : ℝ) {N : ℕ} (U : Fin N → Set SP) (h : S7Concl R U) :
    ∃ (χinf : SP → ℝ) (χ : Fin N → SP → ℝ), Adm R χinf χ := by
  obtain ⟨χinf, χ, h1, h2, h3, _, _, _, _, h8, h9⟩ := h
  exact ⟨χinf, χ, h1, h2, h3, h8, h9⟩

/-! ## The pieces -/

theorem sliceValue_cutoffMul (φ : SP → ℝ) (v : KWA3StaticSlices.SliceCorrection) :
    KWA3SliceCore.sliceValue (KWEnergyStepC3S5Lean240.cutoffMul φ v) =
      fun z => φ z • KWA3SliceCore.sliceValue v z := rfl

/-- Cutting a core field by a smooth function gives a core field. -/
theorem sliceCore_cutoffMul {φ : SP → ℝ} (hφ : ContDiff ℝ ∞ φ) {v : KWA3StaticSlices.SliceCorrection}
    (hv : KWA3SliceCore.SliceCore v) : KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul φ v) := by
  have e := sliceValue_cutoffMul φ v
  have h1 : ContDiff ℝ ∞ (fun z => φ z • KWA3SliceCore.sliceValue v z) := hφ.smul hv.1
  have h2 : HasCompactSupport (fun z => φ z • KWA3SliceCore.sliceValue v z) :=
    hv.2.1.mono (Function.support_smul_subset_right φ (KWA3SliceCore.sliceValue v))
  have h3 : tsupport (fun z => φ z • KWA3SliceCore.sliceValue v z) ⊆ KWA3SliceCore.spatialH :=
    (tsupport_smul_subset_right φ (KWA3SliceCore.sliceValue v)).trans hv.2.2
  unfold KWA3SliceCore.SliceCore
  rw [e]
  exact ⟨h1, h2, h3⟩

theorem phi_smooth {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ} (h1 : ContDiff ℝ ∞ χinf)
    (h2 : ∀ j, ContDiff ℝ ∞ (χ j)) : ∀ i, ContDiff ℝ ∞ (phi χinf χ i)
  | none => h1
  | some j => h2 j

/-- `|χ| ≤ 1` on `spatialH`, from the sum-of-squares clause on `clX`. -/
theorem abs_phi_le_one {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ}
    (h3 : ∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) :
    ∀ i, ∀ z ∈ KWA3SliceCore.spatialH, |phi χinf χ i z| ≤ 1 := by
  intro i z hz
  have hz' : z ∈ clX := by
    show (0 : ℝ) ≤ z 2
    exact le_of_lt (show (0 : ℝ) < z 2 from hz)
  have hs := h3 z hz'
  have hnn : 0 ≤ ∑ j, χ j z ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (χ j z))
  rw [← sq_le_one_iff_abs_le_one]
  cases i with
  | none => show χinf z ^ 2 ≤ 1; linarith
  | some j =>
    show χ j z ^ 2 ≤ 1
    have hj : χ j z ^ 2 ≤ ∑ j, χ j z ^ 2 :=
      Finset.single_le_sum (f := fun j => χ j z ^ 2) (fun j _ => sq_nonneg (χ j z)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (χinf z)]

theorem spatialH_measurable : MeasurableSet KWA3SliceCore.spatialH :=
  measurableSet_lt measurable_const (measurable_pi_apply 2)

/-- Clause 3 for one cutoff, from `|φ| ≤ 1` on `spatialH` (the C2 drop control removes `hb`). -/
theorem restrictKE_cutoff_le (R : ℝ) (hR : 0 ≤ R) {φ : SP → ℝ} (hb : ∀ z ∈ KWA3SliceCore.spatialH, |φ z| ≤ 1)
    {v : KWA3StaticSlices.SliceCorrection} (hv : KWA3SliceCore.SliceCore v)
    (hw : KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul φ v)) :
    ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement _ hw)‖ ≤
      ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖ := by
  have hH : ∀ᵐ z ∂(KWA3SliceMeasure.spatialMeasure.restrict (KWE3RestrictK147Rev.KsetE R)),
      z ∈ KWA3SliceCore.spatialH := by
    rw [KWE3RestrictK147Rev.restrictKE_measure]
    filter_upwards [MeasureTheory.ae_restrict_mem
      ((KWE3RestrictK147Rev.KsetE_measurable R).inter spatialH_measurable)] with z hz
    exact hz.2
  apply MeasureTheory.Lp.norm_le_norm_of_ae_le
  filter_upwards [(KWE3RestrictK147Rev.restrictKE_spec R hR).1 _ hw,
    (KWE3RestrictK147Rev.restrictKE_spec R hR).1 v hv, hH] with z h1 h2 hz
  rw [h1, h2]
  have e : (WithLp.equiv 2 (KWRegularityImports.Slot → ℝ)).symm
        (fun i => KWCSliceJets.sliceCoefficient (KWEnergyStepC3S5Lean240.cutoffMul φ v) z i) =
      φ z • (WithLp.equiv 2 (KWRegularityImports.Slot → ℝ)).symm
        (fun i => KWCSliceJets.sliceCoefficient v z i) := by
    rw [← WithLp.equiv_symm_smul]
    congr 1
    funext i
    simp only [KWCSliceJets.sliceCoefficient, KWEnergyStepC3S5Lean240.cutoffMul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  rw [e, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb z hz)

/-- Clause 4 for one cutoff. -/
theorem tsupport_cutoff_sub (φ : SP → ℝ) (v : KWA3StaticSlices.SliceCorrection) :
    tsupport (KWA3SliceCore.sliceValue (KWEnergyStepC3S5Lean240.cutoffMul φ v)) ⊆ tsupport φ := by
  rw [sliceValue_cutoffMul]; exact tsupport_smul_subset_left _ _

/-- Clauses 3 and 4 for every admissible partition, with the piece witnesses `hw`. -/
theorem clause34 (R : ℝ) (hR : 0 ≤ R) {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ} (hA : Adm R χinf χ)
    {v : KWA3StaticSlices.SliceCorrection} (hv : KWA3SliceCore.SliceCore v) :
    ∃ hw : ∀ i, KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v),
      Clause3 R hR χinf χ v hv hw ∧ Clause4 χinf χ v :=
  ⟨fun i => sliceCore_cutoffMul (phi_smooth hA.1 hA.2.1 i) hv,
    fun i => restrictKE_cutoff_le R hR (abs_phi_le_one hA.2.2.1 i) hv _,
    fun i => tsupport_cutoff_sub _ v⟩

/-! ## The residual: clauses 1 and 2 -/

/-- **Named residual** (clauses 1, 2 and the L² membership of `Hpt` of each piece) for one partition. -/
def GlueEnergy (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    (χinf : SP → ℝ) (χ : Fin N → SP → ℝ) : Prop :=
  ∃ Lc : ℝ, 0 ≤ Lc ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure)
      (hw : ∀ i, KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)),
      ∃ (hmw : ∀ i, MeasureTheory.MemLp
          (KWE3HExt146.Hpt d (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) 2
          KWA3SliceMeasure.spatialMeasure),
        Clause1 R hR χinf χ Lc v hv hw ∧ Clause2 d R hR χinf χ Lc v hv hm hmw

/-- `GlueEnergy` for every admissible partition. -/
def GlueEnergyAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∀ (N : ℕ) (χinf : SP → ℝ) (χ : Fin N → SP → ℝ), Adm R χinf χ → GlueEnergy d R hR χinf χ

theorem glueAnalytic_of_glueEnergy (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    {χinf : SP → ℝ} {χ : Fin N → SP → ℝ} (hA : Adm R χinf χ) (hE : GlueEnergy d R hR χinf χ) :
    GlueAnalytic d R hR χinf χ := by
  obtain ⟨Lc, hLc, hE⟩ := hE
  refine ⟨Lc, hLc, fun v hv hm => ?_⟩
  obtain ⟨hw, h3, h4⟩ := clause34 R hR hA hv
  obtain ⟨hmw, h1, h2⟩ := hE v hv hm hw
  exact ⟨hw, hmw, h1, h2, h3, h4⟩

/-- `GlueAll` from clauses 1-2 alone (clauses 3-4 and the core witnesses proved). -/
theorem glueAll_of_glueEnergyAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R)
    (hE : GlueEnergyAll d R hR) : GlueAll d R hR :=
  (glueAll_iff d R hR).2 fun N χinf χ hA => glueAnalytic_of_glueEnergy d R hR hA (hE N χinf χ hA)

/-- The 308 seam with `GlueAll` replaced by the smaller residual `GlueEnergyAll`. -/
theorem seamG_s7 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (hG : GlueEnergyAll d (seamR d R0) (seamR_nonneg d hd R0)) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  KWEnergyStepC3S12Cover308.seamG d hd hs R0 hK hO hI hE (glueAll_of_glueEnergyAll d _ _ hG)

end KWEnergyStepC3Glue326
