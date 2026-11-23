import Cover308
import Proof287

/-!
# Job energy-stepc3-s12-cover-repair-lean-308: the S12 seam with the corrected cover `PUCoverH`

Pieces are routed through `tsupport piece ⊆ spatialH` (third conjunct of `SliceCore`) plus
`tsupport χ_j ⊆ U j` (246 S7Concl), so the region clause is only read on `U j ∩ spatialH`.
The summation is the accepted 287 `glue_sum` (Proof287.lean:31-54), imported, not re-proved.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S12Cover308

open scoped ContDiff
open KWEnergyStepC3S12Seam287 (Rp knotBall OmegaSet P_knot P_int P_end phi GlueAnalytic seamR seamR_nonneg
  seamR_pos PieceBound glue_sum)
open KWEnergyStepC3S11Lean245 (strip rBall diskD1 P_ordStar)
open KWEnergyStepC3S7Lean246 (rad clX CoverHyp S7 S7Concl)

/-- **The S12 seam at `R = max R_0 (2a)`** from the six leaves and the corrected cover `PUCoverH`. -/
theorem seamH_at (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (_hS5 : KWEnergyStepC3S5Lean240.S5Body d) (hS7 : S7)
    (hPU : PUCoverH d (seamR d R0) (seamR_nonneg d hd R0)) :
    KWEnergyCoreTLean228.StepC3 d (seamR d R0) (seamR_nonneg d hd R0) := by
  choose dp K0 hdp _hdpa hK0 hKb using hK
  obtain ⟨CE, hCE, hEb⟩ := hE
  have hO' : ∀ D : Set (ℝ × ℝ), ∃ dD LD : ℝ, 0 < dD ∧ 0 ≤ LD ∧ (diskD1 d D →
      PieceBound d (seamR d R0) (seamR_nonneg d hd R0) (strip D dD ∩ rBall (7 * seamR d R0 / 4))
        (2 * Real.sqrt 5) LD) := by
    intro D
    by_cases hD : diskD1 d D
    · obtain ⟨dD, LD, h1, h2, h3⟩ := hO D hD
      exact ⟨dD, LD, h1, h2, fun _ w hw hmw hsw => h3 w hw hmw hsw⟩
    · exact ⟨1, 0, one_pos, le_rfl, fun h => absurd h hD⟩
  choose dD LD hdD hLD hDb using hO'
  obtain ⟨h, N, U, hh, ⟨hcov, hreg⟩, hglue⟩ := hPU dp dD hdp hdD
  obtain ⟨χinf, χ, hci, hc, hsq, hsinf, _hinf1, hsU, hsB, hginf, hg⟩ :=
    hS7 d hd hs (seamR d R0) (seamR_pos d hd R0) N U hcov
  have hG := hglue χinf χ hci hc hsq hginf hg
  have hpiece : ∀ i : Option (Fin N), ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      PieceBound d (seamR d R0) (seamR_nonneg d hd R0) (tsupport (phi χinf χ i)) A B := by
    intro i
    cases i with
    | none =>
      refine ⟨CE, 0, hCE, le_rfl, fun w hw hmw hsw => ?_⟩
      have := hEb (seamR d R0) (le_max_left R0 (2 * d.a)) w hw hmw
        (hsw.trans (show tsupport (phi χinf χ none) ⊆ _ from hsinf))
      simpa using this
    | some j =>
      have hsj : tsupport (phi χinf χ (some j)) = tsupport (χ j) := rfl
      rcases hreg j with ⟨p, hp⟩ | ⟨D, hD, hDs⟩ | hΩ
      · refine ⟨2 * K0 p, 0, by linarith [hK0 p], le_rfl, fun w hw hmw hsw => ?_⟩
        rw [hsj] at hsw
        have := hKb p w hw hmw (fun z hz => hp ⟨hsU j (hsw hz), hw.2.2 hz⟩)
        simpa using this
      · refine ⟨2 * Real.sqrt 5, LD D, by positivity, hLD D, fun w hw hmw hsw => ?_⟩
        rw [hsj] at hsw
        exact hDb D hD w hw hmw (fun z hz => ⟨hDs ⟨hsU j (hsw hz), hw.2.2 hz⟩, hsB j (hsw hz)⟩)
      · obtain ⟨C, hC, hCb⟩ := hI h hh
        refine ⟨C, C, hC, hC, fun w hw hmw hsw => ?_⟩
        rw [hsj] at hsw
        have := hCb w hw hmw (fun z hz => ⟨hΩ ⟨hsU j (hsw hz), hw.2.2 hz⟩, hsB j (hsw hz)⟩)
        rw [← mul_add]
        exact this
  choose A B hA hB hAB using hpiece
  exact glue_sum d _ _ χinf χ hG A B hA hB hAB

/-- The S12 statement with the corrected cover (existential consumer form). -/
def SeamStatementH : Prop :=
  ∀ d : KWTargetApproximation.Data, ∀ hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
    ∀ R0 : ℝ,
      P_knot d →                                              -- S10
      P_ordStar d (seamR d R0) (seamR_nonneg d hd R0) →        -- S11*
      P_int d (seamR d R0) (seamR_nonneg d hd R0) →            -- S6*
      P_end d R0 →                                            -- S8
      KWEnergyStepC3S5Lean240.S5Body d →                      -- S5
      S7 →                                                    -- S7*
      PUCoverH d (seamR d R0) (seamR_nonneg d hd R0) →        -- corrected gluing Prop
      ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR

theorem seamH : SeamStatementH := fun d hd hs R0 hK hO hI hE hS5 hS7 hPU =>
  ⟨seamR d R0, seamR_nonneg d hd R0, seamH_at d hd hs R0 hK hO hI hE hS5 hS7 hPU⟩

/-- Discharged form: S5 and S7* are the accepted theorems 240 `s5Body` and 246 `s7`. -/
theorem seamH_discharged (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (hPU : PUCoverH d (seamR d R0) (seamR_nonneg d hd R0)) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  seamH d hd hs R0 hK hO hI hE (KWEnergyStepC3S5Lean240.s5Body d) KWEnergyStepC3S7Lean246.s7 hPU

/-- The consumer binder `hRC3` of Review228 :48-49, given `HRK` at the seam radius (228 R1, still open). -/
theorem hRC3_of_seamH (d : KWTargetApproximation.Data)
    (hleaves : ∀ hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∃ R0 : ℝ, P_knot d ∧ P_ordStar d (seamR d R0) (seamR_nonneg d hd R0) ∧
        P_int d (seamR d R0) (seamR_nonneg d hd R0) ∧ P_end d R0 ∧
        PUCoverH d (seamR d R0) (seamR_nonneg d hd R0) ∧ KWEnergyRestrict170.HRK (seamR d R0)) :
    KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d →
      ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyRestrict170.HRK R ∧ KWEnergyCoreTLean228.StepC3 d R hR := by
  intro hd hs
  obtain ⟨R0, hK, hO, hI, hE, hPU, hRK⟩ := hleaves hd hs
  exact ⟨seamR d R0, seamR_nonneg d hd R0, hRK,
    seamH_at d hd hs R0 hK hO hI hE (KWEnergyStepC3S5Lean240.s5Body d) KWEnergyStepC3S7Lean246.s7 hPU⟩

end KWEnergyStepC3S12Cover308
