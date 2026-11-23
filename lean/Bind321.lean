import Review321
import Split310
/-! Job 321 (ORDINARY-L0-SEAM-BIND-Lean): the box and SeamProp268 conjuncts of
`KWSplit310.seam_of_halves` at `Lm := PhysLm0 k` (306 objects recompiled here as `KWL0321*` with the
D1 `noncomputable def` fix on `corrOf`, `DomT`, `wC`; statements unchanged).
(2) `box_of_P1`: from `KWFinal233.P1 Qstar Ω` and `IsCompact Qstar` (both already hypotheses of
`KWHGL276.CarrierResidualsSeam`) there is `k` with `Ω n ⊆ Q0box k` for EVERY `n`: heights come from
`HeightPatch` (`0 < y ≤ 1 < 4`), tangential coordinates from the bound of the compact `Qstar`
(`k := ⌈r⌉₊`, `a k = k + 3 > r`). `seam_L0_P1`: SeamProp268 at `PhysLm0 k` for every `Gm`, `lam`, via
review-306 `seam_PhysLm0_P1` (box + P1 openness).
(3) `seam_of_halves_L0`: `seam_of_halves` restated with `Lm := PhysLm0 k` and both conjuncts discharged;
only the HalfAt/HalfAt/RGainAt block remains, for every `k` whose box contains the datum. -/
noncomputable section
open Set

namespace KWL0321Bind
open KWTargetPerturbation KWMW268 KWL0321

/-- (2a) Box choice from P1 and compactness of `Qstar`. -/
theorem box_of_P1 (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (hP1 : KWFinal233.P1 Qstar Ω) : ∃ k : ℕ, ∀ n, Ω n ⊆ Q0box k := by
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : KWTargetApproximation.BoundaryPoint)).1 hQ.isBounded
  refine ⟨⌈r⌉₊, fun n p hp => ?_⟩
  obtain ⟨hH, -, hB⟩ := hP1 n
  have hq : ‖KWTargetApproximation.boundaryPoint p‖ ≤ r := mem_closedBall_zero_iff.1 (hr (hB p hp))
  have hy := hH p hp
  have hc : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  refine ⟨fun j => ?_, hy.1, by linarith [hy.2]⟩
  have hj : |p j.castSucc| ≤ r := by
    have h1 : ‖KWTargetApproximation.boundaryPoint p j‖ ≤ ‖KWTargetApproximation.boundaryPoint p‖ :=
      norm_le_pi_norm _ j
    have h2 : KWTargetApproximation.boundaryPoint p j = p j.castSucc := by
      fin_cases j <;> rfl
    rw [h2, Real.norm_eq_abs] at h1
    linarith
  have ha : a ⌈r⌉₊ = (⌈r⌉₊ : ℝ) + 3 := rfl
  rw [ha]
  exact ⟨by linarith [neg_abs_le (p j.castSucc)], by linarith [le_abs_self (p j.castSucc)]⟩

/-- (2b) SeamProp268 at `PhysLm0 k` from the box clause and P1 (review-306 R1, no closedness). -/
theorem seam_L0_P1 (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N k : ℕ)
    (hP1 : KWFinal233.P1 Qstar Ω) (hbox : ∀ n < N, Ω n ⊆ Q0box k)
    (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) : SeamProp268 k (PhysLm0 k) Gm lam Ω N :=
  KWL0321Rev.seam_PhysLm0_P1 k Gm lam Ω N hbox (fun n _ => (hP1 n).2.1)

/-- (2) Both conjuncts at once: some `k` carries the box clause and SeamProp268 at `PhysLm0 k`
for every `Gm`, `lam`. -/
theorem box_seam_L0 (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) :
    ∃ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) ∧
      ∀ (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ), SeamProp268 k (PhysLm0 k) Gm lam Ω N := by
  obtain ⟨k, hk⟩ := box_of_P1 Qstar hQ Ω hP1
  exact ⟨k, fun n _ => hk n, seam_L0_P1 Qstar Ω N k hP1 (fun n _ => hk n)⟩

/-- (3) `KWSplit310.seam_of_halves` with `Lm := PhysLm0 k` and its box and SeamProp268 conjuncts
discharged: only the HalfAt(A302)/HalfAt(Brem)/RGainAt block at `PhysLm0 k` remains, required for
every `k` whose box contains the datum. -/
theorem seam_of_halves_L0
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∀ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) →
        ∃ (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ),
          ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
            KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfA302.A302 k (PhysLm0 k) Gm cut χ) ∧
            KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k (PhysLm0 k) Gm χ (KWSplit310.remCut cut)) ∧
            KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k (PhysLm0 k) Gm)) χ) :
    KWHGL276.CarrierResidualsSeam := by
  refine KWSplit310.seam_of_halves (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => ?_)
  obtain ⟨k, hbox, hseam⟩ := box_seam_L0 Qstar hQ Ω N hP1
  obtain ⟨Gm, cut, hH⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2 k hbox
  exact ⟨k, PhysLm0 k, Gm, cut, hbox, hseam Gm _, hH⟩

end KWL0321Bind
