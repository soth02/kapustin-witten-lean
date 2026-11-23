import Wit356
import Review350
/-! Job 356 (c): the 350 residual row with C1At350 discharged at the literal witness. From 233 `P1` on a compact
`Qstar` (350 review R6, `KWL0350Rev.R6_box_seam_L0`, review-owned Review350.lean:91): one chart index `k` with the
box clause, SeamProp268 at `L0 k` for every `Gm`, `lam`, AND 330 D4 at `L0 k` (`∃ x ∈ XlamS k lam, L0 k x ≠ 0`). -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWC1356
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWL0350

/-- **Card (c)**: 350 residual row at `L0` from `P1`, with the D4 conjunct proved (no `C1At350` hypothesis). -/
theorem row_L0_P1 (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) :
    ∃ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) ∧
      (∀ (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ), SeamProp268 k (L0 k) Gm lam Ω N) ∧
      ∀ lam : ℝ, ∃ x ∈ XlamS k lam, L0 k x ≠ 0 := by
  obtain ⟨k, hbox, hseam⟩ := KWL0350Rev.R6_box_seam_L0 Qstar hQ Ω N hP1
  exact ⟨k, hbox, hseam, fun lam => d4_L0 k lam⟩

end KWC1356
