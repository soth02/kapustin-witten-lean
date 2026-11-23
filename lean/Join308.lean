import Seam308
import Sat308

/-!
# Job energy-stepc3-s12-cover-repair-lean-308: the cover clause discharged

`coverH_sat` (Sat308) proves the corrected cover clause, so `PUCoverH` reduces to its analytic clause alone:
`GlueAll d R hR` (every smooth S7* partition with the 246 gradient clauses glues analytically, 287
`GlueAnalytic`).  `seamG` is the S12 seam with the six leaves and `GlueAll` only; no cover hypothesis remains.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S12Cover308

open scoped ContDiff
open KWEnergyStepC3S12Seam287 (P_knot P_int P_end GlueAnalytic seamR seamR_nonneg seamR_pos)
open KWEnergyStepC3S11Lean245 (P_ordStar)
open KWEnergyStepC3S7Lean246 (clX S7)

/-- The analytic clause of `PUCoverH`, with no cover data (287 `GlueAnalytic` for every admissible partition). -/
def GlueAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∀ (N : ℕ) (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ),
    ContDiff ℝ ∞ χinf → (∀ j, ContDiff ℝ ∞ (χ j)) →
    (∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) →
    tsupport (KWEnergyStepC3S5Lean240.spatialGrad χinf) ⊆ KWE3RestrictK147Rev.KsetE R →
    (∀ j, tsupport (KWEnergyStepC3S5Lean240.spatialGrad (χ j)) ⊆ KWE3RestrictK147Rev.KsetE R) →
    GlueAnalytic d R hR χinf χ

/-- `PUCoverH` follows from its analytic clause: the cover clause is `coverH_sat`. -/
theorem pucoverH_of_glueAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) (hpos : 0 < R)
    (hG : GlueAll d R hR) : PUCoverH d R hR := by
  intro dp dD hdp hdD
  obtain ⟨h, N, U, hh, hcov⟩ := coverH_sat d R hpos dp dD hdp hdD
  exact ⟨h, N, U, hh, hcov, fun χinf χ h1 h2 h3 h4 h5 => hG N χinf χ h1 h2 h3 h4 h5⟩

/-- Seam at `R = max R_0 (2a)` from the six leaves and `GlueAll` (cover clause discharged by `coverH_sat`). -/
theorem seamG_at (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (hS5 : KWEnergyStepC3S5Lean240.S5Body d) (hS7 : S7)
    (hG : GlueAll d (seamR d R0) (seamR_nonneg d hd R0)) :
    KWEnergyCoreTLean228.StepC3 d (seamR d R0) (seamR_nonneg d hd R0) :=
  seamH_at d hd hs R0 hK hO hI hE hS5 hS7 (pucoverH_of_glueAll d _ _ (seamR_pos d hd R0) hG)

/-- **The S12 seam with the cover discharged** (S5, S7* by the accepted 240/246 theorems). -/
theorem seamG (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (hG : GlueAll d (seamR d R0) (seamR_nonneg d hd R0)) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  ⟨seamR d R0, seamR_nonneg d hd R0, seamG_at d hd hs R0 hK hO hI hE (KWEnergyStepC3S5Lean240.s5Body d)
    KWEnergyStepC3S7Lean246.s7 hG⟩

/-- Consumer binder `hRC3` of Review228 :48-49 from the leaves, `GlueAll` and `HRK` (228 R1, open). -/
theorem hRC3_of_seamG (d : KWTargetApproximation.Data)
    (hleaves : ∀ hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∃ R0 : ℝ, P_knot d ∧ P_ordStar d (seamR d R0) (seamR_nonneg d hd R0) ∧
        P_int d (seamR d R0) (seamR_nonneg d hd R0) ∧ P_end d R0 ∧
        GlueAll d (seamR d R0) (seamR_nonneg d hd R0) ∧ KWEnergyRestrict170.HRK (seamR d R0)) :
    KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d →
      ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyRestrict170.HRK R ∧ KWEnergyCoreTLean228.StepC3 d R hR := by
  intro hd hs
  obtain ⟨R0, hK, hO, hI, hE, hG, hRK⟩ := hleaves hd hs
  exact ⟨seamR d R0, seamR_nonneg d hd R0, hRK,
    seamG_at d hd hs R0 hK hO hI hE (KWEnergyStepC3S5Lean240.s5Body d) KWEnergyStepC3S7Lean246.s7 hG⟩

/-- C1 at the seam radius: the corrected cover clause is not refuted under `ValidData` (contrast 287
`seam_vacuous`): it is satisfied for the S10/S11* radii of any leaf data. -/
theorem c1_cover_at_seam (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d) (R0 : ℝ)
    (dp : Fin 2 → ℝ) (dD : Set (ℝ × ℝ) → ℝ) (hdp : ∀ p, 0 < dp p) (hdD : ∀ D, 0 < dD D) :
    ∃ (h : ℝ) (N : ℕ) (U : Fin N → Set KWA3StaticSlices.SpatialPoint), 0 < h ∧
      CoverH d (seamR d R0) h dp dD U :=
  coverH_sat d _ (seamR_pos d hd R0) dp dD hdp hdD

end KWEnergyStepC3S12Cover308
