import Bind321
/-! Review 321 (review-owned, not part of the submission).
R1 minimal form: `seam_of_halves` at `Lm := PhysLm0 k` with SeamProp268 discharged and the box kept as an
EXISTENTIAL conjunct next to the analytic block (the supplier picks one `k`).
R2 comparison: the producer's `∀ k, box k → …` hypothesis implies the R1 hypothesis (via `box_of_P1`), so
`seam_of_halves_L0` is a corollary of R1; R1 asks strictly less of a supplier.
R3 consumer chain: `seam_of_halves_L0` then `KWHGL276.hORD_of_seam` reaches `OrdinaryCalculus nu`. -/
noncomputable section
open Set

namespace KWL0321RevR
open KWTargetPerturbation KWMW268 KWL0321

/-- The analytic block at `Lm := PhysLm0 k` for one `k`, `Gm`, `cut`. -/
def Block (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N k : ℕ)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) : Prop :=
  ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfA302.A302 k (PhysLm0 k) Gm cut χ) ∧
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k (PhysLm0 k) Gm χ (KWSplit310.remCut cut)) ∧
    KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k (PhysLm0 k) Gm)) χ

/-- R1: existential-box form. -/
theorem seam_of_halves_L0_ex
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∃ (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ),
          (∀ n < N, Ω n ⊆ Q0box k) ∧ Block nu Qstar Ω N k Gm cut) :
    KWHGL276.CarrierResidualsSeam := by
  refine KWSplit310.seam_of_halves (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => ?_)
  obtain ⟨k, Gm, cut, hbox, hH⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
  exact ⟨k, PhysLm0 k, Gm, cut, hbox, KWL0321Bind.seam_L0_P1 Qstar Ω N k hP1 hbox Gm _, hH⟩

/-- R2: the producer's universal-box hypothesis yields the R1 hypothesis. -/
theorem forall_to_ex
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∀ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) →
        ∃ (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ), Block nu Qstar Ω N k Gm cut) :
    ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∃ (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ),
          (∀ n < N, Ω n ⊆ Q0box k) ∧ Block nu Qstar Ω N k Gm cut := by
  intro nu h0 h1 Qstar hQ Ω N hP1 hP2
  obtain ⟨k, hk⟩ := KWL0321Bind.box_of_P1 Qstar hQ Ω hP1
  obtain ⟨Gm, cut, hH⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2 k (fun n _ => hk n)
  exact ⟨k, Gm, cut, fun n _ => hk n, hH⟩

/-- R2': the producer's theorem, re-derived through R1 (its hypothesis is definitionally the same
`Block` unfolding as in `seam_of_halves_L0`). -/
theorem seam_of_halves_L0_via_ex
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∀ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) →
        ∃ (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ), Block nu Qstar Ω N k Gm cut) :
    KWHGL276.CarrierResidualsSeam :=
  seam_of_halves_L0_ex (forall_to_ex h)

/-- R2'': the producer's `seam_of_halves_L0` accepts exactly this hypothesis (binder check by
application: `Block` unfolds to the producer's conjunction). -/
theorem producer_accepts_block
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∀ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) →
        ∃ (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ), Block nu Qstar Ω N k Gm cut) :
    KWHGL276.CarrierResidualsSeam :=
  KWL0321Bind.seam_of_halves_L0 h

/-- R3: consumer chain to the hORD shape. -/
theorem hORD_of_L0_ex
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∃ (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ),
          (∀ n < N, Ω n ⊆ Q0box k) ∧ Block nu Qstar Ω N k Gm cut) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  KWHGL276.hORD_of_seam (seam_of_halves_L0_ex h)

end KWL0321RevR
