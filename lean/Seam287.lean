import S7Lean246
import S11Star245

/-!
# Job energy-stepc3-s12-seam-lean-287 (ENERGY-STEPC3-S12-SEAM-Lean): the S12 seam, hypothesis-first

239 PROOF.md row S12 / 232 REVIEW:42-43 (d): guarded [S10] and [S11*] and [S6*] and [S8] and [S5] and [S7*] at
`R = max R_0 (2 a)` give `∃ R hR, StepC3 d R hR` (Split228.lean:26).  S5, S7*, S11* are the accepted Lean Props
(240 `S5Body`, 246 `S7`, 245 `P_ordStar`); S10, S6*, S8 are typed here from 239 row S10 and 232 rows S6 (D1) and S8.
The gluing of the regional bounds (080 G3/G4 cover of the actual regional family, 080 L1 square identity, S5
commutator in L2, 080 L13 restriction monotonicity) is ONE named Prop `PUCover` (outcome (i-) shape); it is a
hypothesis, never an axiom.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S12Seam287

open scoped ContDiff
open KWEnergyStepC3S11Lean245 (strip rBall diskD1 P_ordStar)
open KWEnergyStepC3S7Lean246 (rad clX CoverHyp S7 S7Concl)

/-- 239 row I3: distance to the knot point `(center d j, 0, 0)`. -/
def Rp (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) : ℝ :=
  Real.sqrt ((z 0 - KWTargetApproximation.center d j) ^ 2 + z 1 ^ 2 + z 2 ^ 2)

/-- 239 row I3: knot ball `{R_p < δ}`. -/
def knotBall (d : KWTargetApproximation.Data) (j : Fin 2) (δ : ℝ) : Set KWA3StaticSlices.SpatialPoint :=
  setOf (fun z => Rp d j z < δ)

/-- 232 row S6: interior set `Ω = {r < 2R+2, y > h/2}` (y = `z 2`). -/
def OmegaSet (R h : ℝ) : Set KWA3StaticSlices.SpatialPoint :=
  setOf (fun z => rad z < 2 * R + 2 ∧ h / 2 < z 2)

/-- **S10** `P_knot d` (239 row S10, accepted as written, 239 REVIEW:27-29). -/
def P_knot (d : KWTargetApproximation.Data) : Prop :=
  ∀ j : Fin 2, ∃ dp K0 : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ 0 < K0 ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
      ‖KWE3JetCarrier121.coreElement v hv‖ ≤ 2 * K0 * ‖hm.toLp (KWE3HExt146.Hpt d v)‖

/-- **S6\*** (232 REVIEW:31-33, D1 corrected: support in `Ω ∩ {r ≤ 7R/4}`), for every height `h > 0`
(080 I: `C_Ω = 1 + sup_Ω ‖V‖ + 1/y0`, `y0 = h/2`, finite for every `h > 0`). -/
def P_int (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ OmegaSet R h ∩ rBall (7 * R / 4) →
      ‖KWE3JetCarrier121.coreElement v hv‖ ≤
        C * (‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
          ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖)

/-- **S8** at the radius `R_0` (232 row S8: `∃ R_0 C_E, ∀ R ≥ R_0, tsupport v ⊆ {r > R} → ‖v‖ ≤ C_E ‖Hv‖`). -/
def P_end (d : KWTargetApproximation.Data) (R0 : ℝ) : Prop :=
  ∃ CE : ℝ, 0 ≤ CE ∧ ∀ R : ℝ, R0 ≤ R →
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ setOf (fun z => R < rad z) →
      ‖KWE3JetCarrier121.coreElement v hv‖ ≤ CE * ‖hm.toLp (KWE3HExt146.Hpt d v)‖

/-- The pieces of the partition: `none ↦ χ_∞`, `some j ↦ χ_j`. -/
def phi {N : ℕ} (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ) :
    Option (Fin N) → KWA3StaticSlices.SpatialPoint → ℝ
  | none => χinf
  | some j => χ j

/-- Analytic gluing on one partition (080 L1 square identity + S5 commutator in L2 + 080 L13), as the
consequences the seam reads: every cut piece is a core field with `Hpt ∈ L²`, the E3 norm of `v` is controlled
by the pieces plus the compact L² term, `Hpt` of a piece is controlled by `Hpt v` plus the compact term, the
compact term does not grow under cutting, and a piece lives in the support of its cutoff. -/
def GlueAnalytic (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ) : Prop :=
  ∃ Lc : ℝ, 0 ≤ Lc ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      ∃ (hw : ∀ i, KWA3SliceCore.SliceCore (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v))
        (hmw : ∀ i, MeasureTheory.MemLp
          (KWE3HExt146.Hpt d (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) 2
          KWA3SliceMeasure.spatialMeasure),
        ‖KWE3JetCarrier121.coreElement v hv‖ ≤
          (∑ i, ‖KWE3JetCarrier121.coreElement _ (hw i)‖) +
            Lc * ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖ ∧
        (∀ i, ‖(hmw i).toLp _‖ ≤ ‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
            Lc * ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖) ∧
        (∀ i, ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement _ (hw i))‖ ≤
            ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖) ∧
        (∀ i, tsupport (KWA3SliceCore.sliceValue (KWEnergyStepC3S5Lean240.cutoffMul (phi χinf χ i) v)) ⊆
            tsupport (phi χinf χ i))

/-- **Named gluing Prop (partition-of-unity cover), the (i-) clause.**  For the leaf radii `dp` (S10) and
strip heights `dD` (S11*) there are an interior height `h > 0` and a finite regional family `U` (080 G2-G4:
knot balls, strips over D1 disks, `Ω`) covering `cl X ∩ {r ≤ 7R/4}` (246 residual [H-G-cover]), and every
smooth partition with the 246 S7* gradient clauses glues analytically (`GlueAnalytic`). -/
def PUCover (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∀ (dp : Fin 2 → ℝ) (dD : Set (ℝ × ℝ) → ℝ), (∀ p, 0 < dp p) → (∀ D, 0 < dD D) →
    ∃ (h : ℝ) (N : ℕ) (U : Fin N → Set KWA3StaticSlices.SpatialPoint), 0 < h ∧ CoverHyp R U ∧
      (∀ j, (∃ p, U j ⊆ knotBall d p (dp p)) ∨ (∃ D, diskD1 d D ∧ U j ⊆ strip D (dD D)) ∨
        U j ⊆ OmegaSet R h) ∧
      ∀ (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ),
        ContDiff ℝ ∞ χinf → (∀ j, ContDiff ℝ ∞ (χ j)) →
        (∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) →
        tsupport (KWEnergyStepC3S5Lean240.spatialGrad χinf) ⊆ KWE3RestrictK147Rev.KsetE R →
        (∀ j, tsupport (KWEnergyStepC3S5Lean240.spatialGrad (χ j)) ⊆ KWE3RestrictK147Rev.KsetE R) →
        GlueAnalytic d R hR χinf χ

/-- The seam radius (239 I4). -/
def seamR (d : KWTargetApproximation.Data) (R0 : ℝ) : ℝ := max R0 (2 * d.a)

theorem seamR_nonneg (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d) (R0 : ℝ) :
    0 ≤ seamR d R0 :=
  le_max_of_le_right (by linarith [hd.1])

theorem seamR_pos (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d) (R0 : ℝ) :
    0 < seamR d R0 :=
  lt_max_of_lt_right (by linarith [hd.1])

/-- **The S12 statement** (first test): guarded six leaves at `R = max R_0 (2a)` plus `PUCover` give the
consumer's `∃ R hR, StepC3 d R hR`. -/
def SeamStatement : Prop :=
  ∀ d : KWTargetApproximation.Data, ∀ hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
    ∀ R0 : ℝ,
      P_knot d →                                              -- S10
      P_ordStar d (seamR d R0) (seamR_nonneg d hd R0) →        -- S11*
      P_int d (seamR d R0) (seamR_nonneg d hd R0) →            -- S6*
      P_end d R0 →                                            -- S8
      KWEnergyStepC3S5Lean240.S5Body d →                      -- S5
      S7 →                                                    -- S7*
      PUCover d (seamR d R0) (seamR_nonneg d hd R0) →         -- gluing (i-)
      ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR

end KWEnergyStepC3S12Seam287
