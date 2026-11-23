import Seam272
import Main248
/-! Job 304: ORDINARY-RGAINAT-MWHYPS-Lean.
`RGainAt (-1+nu/2) Ω N (R1t (D268 k Lm Gm)) χ` from `MWHypS` (Seam272.lean:39) and `BProp268`
(Carriers268.lean:133-135) as named hypotheses.  The two imports live on DIFFERENT carriers:
`MWHypS` reads only the seam-aware `XlamS` (Seam272.lean:25), while clause 1 of `BProp268` places the
extension of domain data in the 268 `Xlam`.  The bridge is the one named Prop `ExtSeam268`: the
periodic lift of `ext268 (1_halfSpace · w)` is differentiable on the slab (the seam clause of `XlamS`).
Clause 2 of `BProp268` transfers to `HmuS` through `HmuS_sub` (Seam272.lean:43). -/
noncomputable section
open Set

namespace KWRGainAt304
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

/-- The seam clause for extended domain data (the one further named Prop, outcome (i-)). -/
def ExtSeam268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
    DifferentiableOn ℝ (lift k ((D268 k Lm Gm).ext
      (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)))) Slab

/-- 248's `BProp` on the seam-aware carriers. -/
def BPropS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  KWMW248.BProp (D268 k Lm Gm) lam Ω N (XlamS k lam) (HmuS k)

/-- Transparency: seam-aware `BProp` is exactly `BProp268 ∧ ExtSeam268` on clause 1, and clause 2
transfers along `HmuS_sub`; the converse direction of clause 2 is not claimed. -/
theorem bpropS_of (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hb : BProp268 k Lm Gm lam Ω N) (hs : ExtSeam268 k Lm Gm lam Ω N) :
    BPropS k Lm Gm lam Ω N :=
  ⟨fun n hn w hw => ⟨hs n hn w hw, hb.1 n hn w hw⟩,
   fun n hn mu h1 h2 x hx => hb.2 n hn mu h1 h2 x (HmuS_sub k mu hx)⟩

theorem extSeam_of_bpropS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (h : BPropS k Lm Gm lam Ω N) : ExtSeam268 k Lm Gm lam Ω N :=
  fun n hn w hw => (h.1 n hn w hw).1

/-- `hop` at D268 from the seam-aware MW hypothesis. -/
theorem hop_D268S (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (ha : MWHypS k Lm Gm lam) (hb : BProp268 k Lm Gm lam Ω N)
    (hs : ExtSeam268 k Lm Gm lam Ω N) :
    KWRGain238.RGainOp lam Ω N (KWMW248.R1t (D268 k Lm Gm)) :=
  KWMW248.hop_of_model (D268 k Lm Gm) lam Ω N (XlamS k lam) (KsetS k Lm lam) (HmuS k) ha
    (bpropS_of k Lm Gm lam Ω N hb hs)

/-- Primary (i-): `RGainAt` at D268 for every admissible cutoff, from `MWHypS`, `BProp268`, `ExtSeam268`. -/
theorem rgainAt_D268S (nu : ℝ) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point} (N : ℕ)
    (hP1 : KWFinal233.P1 Qstar Ω) {V : Set Point} {χ : Point → ℝ}
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) V χ)
    (ha : MWHypS k Lm Gm (-1 + nu/2)) (hb : BProp268 k Lm Gm (-1 + nu/2) Ω N)
    (hs : ExtSeam268 k Lm Gm (-1 + nu/2) Ω N) :
    KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k Lm Gm)) χ :=
  KWRGain238.rgainAt_of_op _ N hP1 _ hU (hop_D268S k Lm Gm _ Ω N ha hb hs)

/-- Corollary at 238's cutoff `chi0` (admissibility proved by `chi0_U`). -/
theorem rgainAt_D268S_chi0 (nu : ℝ) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω)
    (ha : MWHypS k Lm Gm (-1 + nu/2)) (hb : BProp268 k Lm Gm (-1 + nu/2) Ω N)
    (hs : ExtSeam268 k Lm Gm (-1 + nu/2) Ω N) :
    KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k Lm Gm)) (KWRGain238.chi0 Qstar hQ) :=
  rgainAt_D268S nu k Lm Gm N hP1 (KWRGain238.chi0_U Qstar hQ) ha hb hs

/-- Same statement with the seam-aware `BPropS` as the single named import besides `MWHypS`. -/
theorem rgainAt_D268_bpropS (nu : ℝ) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) {V : Set Point} {χ : Point → ℝ}
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) V χ)
    (ha : MWHypS k Lm Gm (-1 + nu/2)) (hbS : BPropS k Lm Gm (-1 + nu/2) Ω N) :
    KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k Lm Gm)) χ :=
  KWRGain238.rgainAt_of_op _ N hP1 _ hU
    (KWMW248.hop_of_model (D268 k Lm Gm) _ Ω N (XlamS k _) (KsetS k Lm _) (HmuS k) ha hbS)

end KWRGainAt304
