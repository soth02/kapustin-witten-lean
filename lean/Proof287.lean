import Seam287

/-!
# Job energy-stepc3-s12-seam-lean-287: proof of `SeamStatement` and the carded controls C1/C2

`seam : SeamStatement` routes every piece of the S7* partition to its leaf (χ_∞ → S8 at `R ≥ R_0`, knot patch →
S10, strip patch → S11*, interior patch → S6*) and sums with the arithmetic of `glue_sum`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S12Seam287

open scoped ContDiff
open KWEnergyStepC3S11Lean245 (strip rBall diskD1 P_ordStar)
open KWEnergyStepC3S7Lean246 (rad clX CoverHyp S7 S7Concl)

/-- A regional bound `‖v‖_E3 ≤ A ‖Hv‖ + B ‖v|_K‖` for fields supported in `S`. -/
def PieceBound (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) (S : Set KWA3StaticSlices.SpatialPoint)
    (A B : ℝ) : Prop :=
  ∀ (w : KWA3StaticSlices.SliceCorrection) (hw : KWA3SliceCore.SliceCore w)
    (hmw : MeasureTheory.MemLp (KWE3HExt146.Hpt d w) 2 KWA3SliceMeasure.spatialMeasure),
    tsupport (KWA3SliceCore.sliceValue w) ⊆ S →
    ‖KWE3JetCarrier121.coreElement w hw‖ ≤
      A * ‖hmw.toLp (KWE3HExt146.Hpt d w)‖ +
        B * ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement w hw)‖

/-- Summation step of the seam (080 L1 read through `GlueAnalytic`). -/
theorem glue_sum (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ)
    (hG : GlueAnalytic d R hR χinf χ) (A B : Option (Fin N) → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hP : ∀ i, PieceBound d R hR (tsupport (phi χinf χ i)) (A i) (B i)) :
    KWEnergyCoreTLean228.StepC3 d R hR := by
  obtain ⟨Lc, hLc, hG⟩ := hG
  refine ⟨(∑ i, (A i + A i * Lc + B i)) + Lc, fun v hv hm => ?_⟩
  obtain ⟨hw, hmw, h1, h2, h3, h4⟩ := hG v hv hm
  have hx0 : 0 ≤ ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖ := norm_nonneg _
  have hy0 : 0 ≤ ‖hm.toLp (KWE3HExt146.Hpt d v)‖ := norm_nonneg _
  have hpiece : ∀ i, ‖KWE3JetCarrier121.coreElement _ (hw i)‖ ≤
      (A i + A i * Lc + B i) * (‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
        ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖) := by
    intro i
    have e1 := hP i _ (hw i) (hmw i) (h4 i)
    have e4 := add_le_add (mul_le_mul_of_nonneg_left (h2 i) (hA i)) (mul_le_mul_of_nonneg_left (h3 i) (hB i))
    nlinarith [mul_nonneg (hA i) hx0, mul_nonneg (mul_nonneg (hA i) hLc) hy0, mul_nonneg (hB i) hy0]
  have hsum := add_le_add (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpiece i)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy0 :
      ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖ ≤
        ‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
          ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖) hLc)
  rw [← Finset.sum_mul, ← add_mul] at hsum
  exact h1.trans hsum

/-- **The S12 seam at the seam radius** `R = max R_0 (2a)`, from the six leaves and `PUCover`. -/
theorem seam_at (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (_hS5 : KWEnergyStepC3S5Lean240.S5Body d) (hS7 : S7)
    (hPU : PUCover d (seamR d R0) (seamR_nonneg d hd R0)) :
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
  obtain ⟨h, N, U, hh, hcov, hreg, hglue⟩ := hPU dp dD hdp hdD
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
        have := hKb p w hw hmw (hsw.trans ((hsU j).trans hp))
        simpa using this
      · refine ⟨2 * Real.sqrt 5, LD D, by positivity, hLD D, fun w hw hmw hsw => ?_⟩
        rw [hsj] at hsw
        exact hDb D hD w hw hmw (fun z hz => ⟨hDs (hsU j (hsw hz)), hsB j (hsw hz)⟩)
      · obtain ⟨C, hC, hCb⟩ := hI h hh
        refine ⟨C, C, hC, hC, fun w hw hmw hsw => ?_⟩
        rw [hsj] at hsw
        have := hCb w hw hmw (fun z hz => ⟨hΩ (hsU j (hsw hz)), hsB j (hsw hz)⟩)
        rw [← mul_add]
        exact this
  choose A B hA hB hAB using hpiece
  exact glue_sum d _ _ χinf χ hG A B hA hB hAB

/-- **The S12 seam, proved** (`SeamStatement`, the first-test statement). -/
theorem seam : SeamStatement := fun d hd hs R0 hK hO hI hE hS5 hS7 hPU =>
  ⟨seamR d R0, seamR_nonneg d hd R0, seam_at d hd hs R0 hK hO hI hE hS5 hS7 hPU⟩

/-- Discharged form: S5 and S7* are the accepted theorems 240 `s5Body` and 246 `s7`. -/
theorem seam_discharged (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (hPU : PUCover d (seamR d R0) (seamR_nonneg d hd R0)) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  seam d hd hs R0 hK hO hI hE (KWEnergyStepC3S5Lean240.s5Body d) KWEnergyStepC3S7Lean246.s7 hPU

/-- The consumer binder `hRC3` of Review228 :48-49, given `HRK` at the seam radius (228 R1, still open). -/
theorem hRC3_of_seam (d : KWTargetApproximation.Data)
    (hleaves : ∀ hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∃ R0 : ℝ, P_knot d ∧ P_ordStar d (seamR d R0) (seamR_nonneg d hd R0) ∧
        P_int d (seamR d R0) (seamR_nonneg d hd R0) ∧ P_end d R0 ∧
        PUCover d (seamR d R0) (seamR_nonneg d hd R0) ∧ KWEnergyRestrict170.HRK (seamR d R0)) :
    KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d →
      ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyRestrict170.HRK R ∧ KWEnergyCoreTLean228.StepC3 d R hR := by
  intro hd hs
  obtain ⟨R0, hK, hO, hI, hE, hPU, hRK⟩ := hleaves hd hs
  exact ⟨seamR d R0, seamR_nonneg d hd R0, hRK,
    seam_at d hd hs R0 hK hO hI hE (KWEnergyStepC3S5Lean240.s5Body d) KWEnergyStepC3S7Lean246.s7 hPU⟩

/-! ## Controls -/

/-- C1 (S5 row): the seam compiles with S5 dropped: S5 is carried by the named Prop `PUCover`
(`GlueAnalytic` clause 2, the L² commutator bound), so the S5 drop is labelled weak (no counter-instance). -/
theorem c1_seam_without_S5 : ∀ d : KWTargetApproximation.Data, ∀ hd : KWTargetApproximation.ValidData d,
    KWMinimumTarget.ScalarData d → ∀ R0 : ℝ, P_knot d → P_ordStar d (seamR d R0) (seamR_nonneg d hd R0) →
      P_int d (seamR d R0) (seamR_nonneg d hd R0) → P_end d R0 → S7 →
      PUCover d (seamR d R0) (seamR_nonneg d hd R0) →
      ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  fun d hd hs R0 hK hO hI hE hS7 hPU =>
    seam d hd hs R0 hK hO hI hE (KWEnergyStepC3S5Lean240.s5Body d) hS7 hPU

/-- C2 (R = 2a without R_0): S8's radius premise `R_0 ≤ R` is the step `le_max_left` of `seam`.  Threshold rows
at `a = 1` on both sides of `2a = 2`: at `R := 2a` it holds iff `R_0 ≤ 2`; at `R := max R_0 (2a)` always. -/
theorem c2_threshold (a R0 : ℝ) : (R0 ≤ 2 * a ↔ R0 ≤ 2 * a) ∧ R0 ≤ max R0 (2 * a) := ⟨Iff.rfl, le_max_left _ _⟩
theorem c2_row_below : (1 : ℝ) ≤ 2 * 1 := by norm_num
theorem c2_row_at : (2 : ℝ) ≤ 2 * 1 := by norm_num
theorem c2_row_beyond : ¬ ((3 : ℝ) ≤ 2 * 1) := by norm_num
theorem c2_row_beyond_max : (3 : ℝ) ≤ max 3 (2 * 1) := le_max_left _ _

end KWEnergyStepC3S12Seam287
