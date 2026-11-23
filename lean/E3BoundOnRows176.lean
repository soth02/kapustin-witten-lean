import E3JetRows168
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Job e3-infra-c4-boundon-rows-lean-176 (E3-INFRA-C4-WEAK-ROWS-Lean, BoundOn-only repair of 168).

Route (review 168 D1): no background-regularity hypothesis.  At every point `z` the row
expression is a linear map `rowMap d z` of the 96-coefficient jet value; on the core it is the
accepted pointwise operator (`Hpt_jet_split`, 168).  For `X ∈ E3` take the closure: along a
subsequence both the jet values and `H X` converge a.e., and `rowMap d z` is continuous
(finite dimension), so `H X = rowMap (X)` a.e.  The only analytic input is the agreement of
`H` with `Hpt d` on the core, which is the first conjunct of the accepted `H_ext` from
`BoundOn (Hpt d) C`. -/

set_option autoImplicit false
noncomputable section
namespace KWE3BoundOnRows176
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra KWOperatorConjugation
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open KWA3StaticTimeSplit KWA3OutputL2 KWPrincipalSymbol KWRegularityImports
open KWE3HExt146 KWE3WeakForm122 KWE3WeakRows157 KWE3JetRows168 MeasureTheory Set Filter
open scoped Topology

/-- Field values read off the Hardy slot of a jet value: `v = y · (v / y)`. -/
noncomputable def fldOf (y : ℝ) (s : Fin 2) (w : SliceJetValue) : Fields :=
  fun i k => y * w (0, (s, i, k))

/-- Jets read off the three derivative slots of a jet value (zero time row). -/
noncomputable def jetOf (s : Fin 2) (w : SliceJetValue) : Jets :=
  fun axis => Fin.cases (fun _ _ => 0) (fun j i k => w (j.succ, (s, i, k))) axis

/-- **Row map** at `z`: the eight rows `V_z(v) + Σ_k K_k ∂_k v` evaluated on a jet value. -/
noncomputable def rowMap (d : Data) (z : SpatialPoint) (w : SliceJetValue) : OutputValue :=
  pack (Vrow d z (fldOf (z 2) 0 w) (fldOf (z 2) 1 w)) + pack (Krow (jetOf 0 w) (jetOf 1 w))

theorem fldOf_add (y : ℝ) (s : Fin 2) (w w' : SliceJetValue) :
    fldOf y s (w + w') = fldOf y s w + fldOf y s w' := by
  funext i k; simp [fldOf, mul_add]

theorem fldOf_smul (y c : ℝ) (s : Fin 2) (w : SliceJetValue) :
    fldOf y s (c • w) = c • fldOf y s w := by
  funext i k; simp [fldOf]; ring

theorem jetOf_add (s : Fin 2) (w w' : SliceJetValue) :
    jetOf s (w + w') = jetOf s w + jetOf s w' := by
  funext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis <;> simp [jetOf]

theorem jetOf_smul (c : ℝ) (s : Fin 2) (w : SliceJetValue) :
    jetOf s (c • w) = c • jetOf s w := by
  funext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis <;> simp [jetOf]

/-- `rowMap d z` as a linear map. -/
noncomputable def rowLin (d : Data) (z : SpatialPoint) : SliceJetValue →ₗ[ℝ] OutputValue where
  toFun := rowMap d z
  map_add' w w' := by
    simp only [rowMap, fldOf_add, jetOf_add, Vrow_add, Krow_add, pack_add]; abel
  map_smul' c w := by
    simp only [rowMap, fldOf_smul, jetOf_smul, Vrow_smul, Krow_smul, pack_smul, RingHom.id_apply,
      smul_add]

theorem rowMap_continuous (d : Data) (z : SpatialPoint) : Continuous (rowMap d z) :=
  (rowLin d z).continuous_of_finiteDimensional

/-- Pointwise bridge on the open half-space: the core operator is the row map of the jet. -/
theorem Hpt_eq_rowMap (d : Data) (v : SliceCorrection) (z : SpatialPoint) (hy : z 2 ≠ 0) :
    Hpt d v z = rowMap d z (sliceEnergyJet v z) := by
  have hf : ∀ s : Fin 2, fldOf (z 2) s (sliceEnergyJet v z) =
      if s = 0 then v.1 z else v.2 z := by
    intro s; funext i k
    fin_cases s <;>
      simp [fldOf, sliceEnergyJet_hardy, sliceCoefficient] <;> field_simp
  have hj : ∀ s : Fin 2, jetOf s (sliceEnergyJet v z) =
      if s = 0 then sliceJets v.1 z else sliceJets v.2 z := by
    intro s; funext axis i k
    refine Fin.cases ?_ (fun j => ?_) axis
    · fin_cases s <;> simp [jetOf, sliceJets]
    · fin_cases s <;> simp [jetOf, sliceJets, sliceEnergyJet_derivative, sliceCoefficient]
  rw [Hpt_jet_split, rowMap, hf 0, hf 1, hj 0, hj 1]; simp

/-- **First test (core rows, BoundOn only).** For any `H` agreeing a.e. with `Hpt d` on the
core, `H (core v) = rowMap (jet v)` a.e. -/
theorem core_rowMap (d : Data) (H : E3 →L[ℝ] OutL2)
    (hH : ∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v)
    (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure]
      fun z => rowMap d z ((coreElement v hv : SliceJetL2) z) := by
  have hH' : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  filter_upwards [hH v hv, coreElement_represents v hv, hH'] with z h1 h2 hz
  rw [h1, h2]; exact Hpt_eq_rowMap d v z (ne_of_gt hz)

/-- **E3 rows (BoundOn only).** Every `X ∈ E3`: `H X = rowMap (X)` a.e., by the a.e.
subsequence limit along the dense core. -/
theorem E3_rowMap (d : Data) (H : E3 →L[ℝ] OutL2)
    (hH : ∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v)
    (X : E3) :
    (fun z => H X z) =ᵐ[spatialMeasure] fun z => rowMap d z ((X : SliceJetL2) z) := by
  refine coreElement_denseRange.induction_on X ?_ (fun p => core_rowMap d H hH p.1 p.2)
  refine IsSeqClosed.isClosed (fun Xs X hXs hlim => ?_)
  have h1 : Tendsto (fun n => (Xs n : SliceJetL2)) atTop (𝓝 (X : SliceJetL2)) :=
    (continuous_subtype_val.tendsto X).comp hlim
  obtain ⟨ns, hns, hae1⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2 : Tendsto (fun n => H (Xs (ns n))) atTop (𝓝 (H X)) :=
    (H.continuous.tendsto X).comp (hlim.comp hns.tendsto_atTop)
  obtain ⟨ms, hms, hae2⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have hall : ∀ᵐ z ∂spatialMeasure, ∀ n, H (Xs n) z = rowMap d z ((Xs n : SliceJetL2) z) :=
    ae_all_iff.mpr (fun n => hXs n)
  filter_upwards [hae1, hae2, hall] with z hz1 hz2 hz3
  have hA : Tendsto (fun i => rowMap d z ((Xs (ns (ms i)) : SliceJetL2) z)) atTop
      (𝓝 (rowMap d z ((X : SliceJetL2) z))) :=
    ((rowMap_continuous d z).tendsto _).comp (hz1.comp hms.tendsto_atTop)
  have hB : Tendsto (fun i => rowMap d z ((Xs (ns (ms i)) : SliceJetL2) z)) atTop
      (𝓝 (H X z)) := by
    refine hz2.congr (fun i => ?_); exact hz3 _
  exact tendsto_nhds_unique hB hA

/-- The row map's field slot is the realization `v = y f` of review 121, a.e. -/
theorem fldOf_realize (X : E3) (s : Fin 2) :
    ∀ᵐ z ∂spatialMeasure, ∀ i k, fldOf (z 2) s ((X : SliceJetL2) z) i k = realize X z (s, i, k) := by
  filter_upwards [hardyProj.coeFn_compLpL (p := 2) (μ := spatialMeasure) (X : SliceJetL2)]
    with z hz
  intro i k
  simp only [fldOf, realize, hardyPart, PiLp.smul_apply, smul_eq_mul]
  rw [hz]; rfl

/-- **Weak rows on E3 (generic `H`).** For any `H` agreeing with `Hpt d` on the core,
`H X = 0` iff all eight rows of `rowMap (X)` vanish weakly against `spatialH` tests. -/
theorem E3_rows_iff_of_agree (d : Data) (H : E3 →L[ℝ] OutL2)
    (hH : ∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v)
    (X : E3) :
    H X = 0 ↔ ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
      ∫ z, rowMap d z ((X : SliceJetL2) z) (r, k) * φ z ∂spatialMeasure = 0 := by
  have he : ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ),
      ∫ z, rowComp (H X) r k z * φ z ∂spatialMeasure =
        ∫ z, rowMap d z ((X : SliceJetL2) z) (r, k) * φ z ∂spatialMeasure := by
    intro r k φ
    apply integral_congr_ae
    filter_upwards [E3_rowMap d H hH X] with z hz
    simp only [rowComp, hz]
  rw [eq_zero_iff_rows]
  constructor
  · intro h r k φ hφ; rw [← he]; exact h r k φ hφ
  · intro h r k φ hφ; rw [he]; exact h r k φ hφ

/-- **Card target (i), BoundOn only.** The accepted C2 operator `HA d hB` (157/146): for every
`X ∈ E3`, `H_E3 X = 0` iff each of the eight rows `V_z(y f) + Σ_k K_k ∂_k` of the E3 jet of `X`
vanishes weakly on `spatialH`.  Sole analytic hypothesis: `BoundOn (Hpt d) C`. -/
theorem E3_rows_iff (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3) :
    HA d hB X = 0 ↔ ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
      ∫ z, rowMap d z ((X : SliceJetL2) z) (r, k) * φ z ∂spatialMeasure = 0 :=
  E3_rows_iff_of_agree d (HA d hB) (HA_core d hB) X

/-- The same for the existential operator of the accepted `H_ext` (146): some `H` with the
C2 core agreement and bound `C` has the E3 weak-row characterization. -/
theorem H_ext_rows (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) :
    ∃ H : E3 →L[ℝ] OutL2,
      (∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v) ∧
      (∀ X : E3, ‖H X‖ ≤ C * ‖X‖) ∧
      (∀ X : E3, H X = 0 ↔ ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ),
        IsTestOn spatialH φ →
          ∫ z, rowMap d z ((X : SliceJetL2) z) (r, k) * φ z ∂spatialMeasure = 0) := by
  obtain ⟨H, h1, h2⟩ := H_ext d C hB
  exact ⟨H, h1, h2, fun X => E3_rows_iff_of_agree d H h1 X⟩

end KWE3BoundOnRows176

#print axioms KWE3BoundOnRows176.E3_rowMap
#print axioms KWE3BoundOnRows176.E3_rows_iff
#print axioms KWE3BoundOnRows176.H_ext_rows
#print axioms KWE3BoundOnRows176.fldOf_realize
