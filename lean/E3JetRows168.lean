import E3WeakRows157

/-! Job e3-infra-c4-jet-rows-lean-168 (E3-INFRA-C4-WEAK-ROWS-Lean, jet-slot repair of 157).

First test (PLAN "First test"): the actual transverse expression `KWA3StaticSlices.transverse d v z`
is the sum of a zeroth-order slot `Vrow d z (v z)` and a jet slot `Krow (sliceJets v z)`.
`Vrow` is linear in the field value with coefficients that are the static background at `z`.
`Krow` is linear in the jets and independent of `d` and `z` (constant KPS coefficients).
Both slots are spelled out from `orderedRows`/`normalize`.

Core jet-slot rows: for a `SliceCore` field, each row pairing of the accepted C2 operator
`HA d hB` (157) equals the pairing of `pack (Vrow …) + pack (Krow …)`.

Local boundedness of the `Vrow` coefficients is NOT proved.  `Data.scalar` is unconstrained, and
the background carries `exp (-U d)` and `gradient (U d)`.  It is carried as the named
hypothesis `BgLocBdd d` only in the statement that records the missing object. -/

set_option autoImplicit false
noncomputable section
namespace KWE3JetRows168
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra KWOperatorConjugation
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open KWA3StaticTimeSplit KWA3OutputL2 KWPrincipalSymbol KWRegularityImports
open KWE3HExt146 KWE3WeakForm122 KWE3WeakRows157 MeasureTheory Set

/-- Zeroth-order (potential) slot `V_z`: its only coefficients are the actual static
background `(staticSliceBackground d).1 z`, `(staticSliceBackground d).2 z`. -/
noncomputable def Vrow (d : Data) (z : SpatialPoint) (a b : Fields) :
    KWAlignedAugmentedSource.Value :=
  normalize (orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z) a b 0 0)

/-- Jet slot `Σ_k K_k ∂_k`: background-free, constant coefficients. -/
noncomputable def Krow (da db : Jets) : KWAlignedAugmentedSource.Value :=
  normalize (orderedRows 0 0 0 0 da db)

/-- **First test, linear split.** -/
theorem transverse_jet_split (d : Data) (v : SliceCorrection) (z : SpatialPoint) :
    transverse d v z =
      Vrow d z (v.1 z) (v.2 z) + Krow (sliceJets v.1 z) (sliceJets v.2 z) := by
  rw [transverse, rows_derivative_split, KWE3HExt146.normalize_add]; rfl

theorem Vrow_add (d : Data) (z : SpatialPoint) (a b a' b' : Fields) :
    Vrow d z (a + a') (b + b') = Vrow d z a b + Vrow d z a' b' := by
  have h := orderedRows_add ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
    a b a' b' 0 0 0 0
  simp only [add_zero] at h
  rw [Vrow, h, KWE3HExt146.normalize_add]; rfl

theorem Vrow_smul (d : Data) (z : SpatialPoint) (c : ℝ) (a b : Fields) :
    Vrow d z (c • a) (c • b) = c • Vrow d z a b := by
  have h := orderedRows_smul ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
    a b 0 0 c
  simp only [smul_zero] at h
  rw [Vrow, h, KWE3HExt146.normalize_smul]; rfl

theorem Krow_add (da db da' db' : Jets) :
    Krow (da + da') (db + db') = Krow da db + Krow da' db' := by
  have h := orderedRows_add 0 0 0 0 0 0 da db da' db'
  simp only [add_zero] at h
  rw [Krow, h, KWE3HExt146.normalize_add]; rfl

theorem Krow_smul (c : ℝ) (da db : Jets) : Krow (c • da) (c • db) = c • Krow da db := by
  have h := orderedRows_smul 0 0 0 0 da db c
  simp only [smul_zero] at h
  rw [Krow, h, KWE3HExt146.normalize_smul]; rfl

/-- The `Vrow` coefficients at `z` depend on `(d, z)` only through the background value at `z`. -/
theorem Vrow_background (d d' : Data) (z z' : SpatialPoint)
    (h1 : (staticSliceBackground d).1 z = (staticSliceBackground d').1 z')
    (h2 : (staticSliceBackground d).2 z = (staticSliceBackground d').2 z') (a b : Fields) :
    Vrow d z a b = Vrow d' z' a b := by
  simp only [Vrow, h1, h2]

/-- Packed split of the C2 pointwise operator. -/
theorem Hpt_jet_split (d : Data) (v : SliceCorrection) (z : SpatialPoint) :
    Hpt d v z = pack (Vrow d z (v.1 z) (v.2 z)) + pack (Krow (sliceJets v.1 z) (sliceJets v.2 z)) := by
  rw [Hpt, transverse_jet_split, pack_add]

/-- **Core jet-slot rows** (PARTIAL (ii) deliverable).  For a `SliceCore` field, the weak pairing
of row `r`, slot `k` of the accepted C2 operator equals the pairing of the jet-slot row
expression `V_z (v z) + Σ_k K_k ∂_k v`, written from `orderedRows`/`normalize`. -/
theorem core_jet_rows (d : Data) {C : ℝ} (hB : BoundOn (Hpt d) C)
    (v : SliceCorrection) (hv : SliceCore v) (r : Fin 8) (k : Fin 3)
    (φ : SpatialPoint → ℝ) :
    ∫ z, rowComp (HA d hB (coreElement v hv)) r k z * φ z ∂spatialMeasure =
      ∫ z, (pack (Vrow d z (v.1 z) (v.2 z)) +
              pack (Krow (sliceJets v.1 z) (sliceJets v.2 z))) (r, k) * φ z ∂spatialMeasure := by
  apply integral_congr_ae
  filter_upwards [HA_core d hB v hv] with z hz
  simp only [rowComp, hz, Hpt_jet_split]

/-- Core iff with the jet-slot rows: `H_E3 (core v) = 0` iff every jet-slot row pairing
vanishes against every `spatialH` test. -/
theorem core_jet_rows_iff (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C)
    (v : SliceCorrection) (hv : SliceCore v) :
    HA d hB (coreElement v hv) = 0 ↔
      ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
        ∫ z, (pack (Vrow d z (v.1 z) (v.2 z)) +
              pack (Krow (sliceJets v.1 z) (sliceJets v.2 z))) (r, k) * φ z ∂spatialMeasure = 0 := by
  rw [weak_rows_iff d C hB]
  constructor
  · intro h r k φ hφ
    rw [← core_jet_rows d hB v hv r k φ]; exact h r k φ hφ
  · intro h r k φ hφ
    rw [core_jet_rows d hB v hv r k φ]; exact h r k φ hφ

/-- The missing object (L0-REG, background half): the actual static background is bounded on
every compact subset of `spatialH`.  Not proved anywhere in the pinned closure; `Data.scalar` is
an unconstrained function. -/
def BgLocBdd (d : Data) : Prop :=
  ∀ K : Set SpatialPoint, IsCompact K → K ⊆ spatialH → ∃ M : ℝ, ∀ z ∈ K, ∀ (i : Fin 4) (k : Fin 3),
    |(staticSliceBackground d).1 z i k| ≤ M ∧ |(staticSliceBackground d).2 z i k| ≤ M

end KWE3JetRows168

#print axioms KWE3JetRows168.transverse_jet_split
#print axioms KWE3JetRows168.Vrow_add
#print axioms KWE3JetRows168.Krow_add
#print axioms KWE3JetRows168.core_jet_rows
#print axioms KWE3JetRows168.core_jet_rows_iff
