import Review321R
import Export356
import HalfA302
import Half303
import RGainAt304
/-! Job 362 (ORDINARY-L0-BLOCK-Lean): the 321 R1 `Block` at `Lm := KWL0321.PhysLm0 k`, assembled from the
accepted suppliers 302 (`halfAt_A`), 304 (`rgainAt_D268S`) and the 339 HalfAt(Brem) body taken as the hypothesis
`hBrem` (the name `HremLocal` is NOT defined here), then `KWL0321RevR.hORD_of_L0_ex`, with the chart index `k`
and its box clause supplied by 356 `KWC1356.row_L0_P1`.
Bridge (card (a)): `KWC1356`'s `L0 k` is `KWL0350.L0 k` (transport of `physicalLinear bg149`), while the Block
reads `KWL0321.PhysLm0 k` (transport of `physicalLinear standardReference`). These are distinct constants and
`rfl` fails (controls/src/Probe362.lean); only the box conjunct of `row_L0_P1` is consumed below. -/
noncomputable section
open Set

namespace KWL0Block362
open KWTargetPerturbation KWMW268 KWMW272 KWL0321

/-- (b) The R1 Block at `PhysLm0 k` from five named leaves, each with its accepted supplier row:
`hG` NearGainS (HalfA302.lean:29) and `hb` BProp268 clause 2 feed `KWHalfA302.halfAt_A` (HalfA302.lean:73);
`hBrem` is the 339 HalfAt(Brem) body at `remCut cut` (339 STATEMENT.md; 339 REVIEW accepted (b));
`ha` MWHypS (Seam272.lean:39), `hb` BProp268 (Carriers268.lean:132) and `hs` ExtSeam268 (RGainAt304.lean:17)
feed `KWRGainAt304.rgainAt_D268S` (RGainAt304.lean:49). The join itself is only the conjunction. -/
theorem block_of_leaves (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point)
    (N k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) (hP1 : KWFinal233.P1 Qstar Ω)
    (ha : MWHypS k (PhysLm0 k) Gm (-1 + nu/2))
    (hb : BProp268 k (PhysLm0 k) Gm (-1 + nu/2) Ω N)
    (hs : KWRGainAt304.ExtSeam268 k (PhysLm0 k) Gm (-1 + nu/2) Ω N)
    (hG : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWHalfA302.NearGainS k (PhysLm0 k) Gm cut χ (-1 + nu/2) Ω N)
    (hBrem : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k (PhysLm0 k) Gm χ (KWSplit310.remCut cut))) :
    KWL0321RevR.Block nu Qstar Ω N k Gm cut :=
  fun χ hU => ⟨KWHalfA302.halfAt_A nu Qstar Ω N hP1 k (PhysLm0 k) Gm cut χ hU (hG χ hU) hb, hBrem χ hU,
    KWRGainAt304.rgainAt_D268S nu k (PhysLm0 k) Gm N hP1 hU ha hb hs⟩

/-- The five leaves at one `(nu, Qstar, Ω, N, k, Gm, cut)`, as one conjunction (no new content). -/
def Leaves362 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N k : ℕ)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) : Prop :=
  MWHypS k (PhysLm0 k) Gm (-1 + nu/2) ∧
  BProp268 k (PhysLm0 k) Gm (-1 + nu/2) Ω N ∧
  KWRGainAt304.ExtSeam268 k (PhysLm0 k) Gm (-1 + nu/2) Ω N ∧
  (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    KWHalfA302.NearGainS k (PhysLm0 k) Gm cut χ (-1 + nu/2) Ω N) ∧
  (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k (PhysLm0 k) Gm χ (KWSplit310.remCut cut)))

theorem block_of_Leaves362 {nu : ℝ} {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    {N k : ℕ} {Gm : MSource k →ₗ[ℝ] MState k} {cut : ℕ → Point → ℝ} (hP1 : KWFinal233.P1 Qstar Ω)
    (h : Leaves362 nu Qstar Ω N k Gm cut) : KWL0321RevR.Block nu Qstar Ω N k Gm cut :=
  block_of_leaves nu Qstar Ω N k Gm cut hP1 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- (c) hORD at L0 through `KWL0321RevR.hORD_of_L0_ex` (Review321R.lean:69). The chart index `k` and the box
clause come from 356 `KWC1356.row_L0_P1` (Export356.lean:14); its SeamProp268-at-`KWL0350.L0` and D4-at-`KWL0350.L0`
conjuncts are NOT used (the R1 Block is at `PhysLm0 k`). P-INST: for every box-admissible `k` a supplier picks
`Gm` (:= G~) and `cut` (P3 cutoff) carrying the five leaves. -/
theorem hORD_L0_block
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∀ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) →
        ∃ (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ), Leaves362 nu Qstar Ω N k Gm cut) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  KWL0321RevR.hORD_of_L0_ex (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, hbox, -, -⟩ := KWC1356.row_L0_P1 Qstar hQ Ω N hP1
    obtain ⟨Gm, cut, hL⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2 k hbox
    exact ⟨k, Gm, cut, hbox, block_of_Leaves362 hP1 hL⟩)

/-- (c') Minimal existential form (R1 shape): one `k` with the box and one `(Gm, cut)` suffice. -/
theorem hORD_L0_block_ex
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∃ (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ),
          (∀ n < N, Ω n ⊆ Q0box k) ∧ Leaves362 nu Qstar Ω N k Gm cut) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  KWL0321RevR.hORD_of_L0_ex (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, Gm, cut, hbox, hL⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
    exact ⟨k, Gm, cut, hbox, block_of_Leaves362 hP1 hL⟩)

end KWL0Block362
