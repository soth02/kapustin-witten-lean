import OneSided419
import HalfA302
import Half303
/-! Job 419 (d) compiled join rows. Each accepted join reads `HmuS_sub` (Seam272.lean:43) only to reach
`WeightedHolderOn (Ω (n+1))`; on the primed carriers that read is `hmuS1_weightedHolder` (box binder, nesting,
`KWFinal233.P1` height patch), and the ceiling weight is never read. -/
noncomputable section
open Set

namespace KWOneSided419R
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419

/-- 303 row (Half303.lean:77-78): the realization premise `RealizeH` holds outright on `HmuS1`. -/
theorem row303_realizeH_S1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hbox : ∀ n < N, Ω n ⊆ Q0box k) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (hH : ∀ n, KWA3HolderSpace.HeightPatch (Ω n)) :
    KWHalfB303.RealizeH (D268 k Lm Gm) lam Ω N (HmuS1 k) :=
  fun n hn _ _ _ _ hx => hmuS1_weightedHolder (hH (n + 1)) ((hP2 n).trans (hbox n hn)) hx

/-- 302's `NearGainS` with the target carrier `HmuS` replaced by `HmuS1` (nothing else changed). -/
def NearGainS1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (χ : Point → ℝ) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (Ω n) f → KWA3HolderSpace.WeightedHolderOn (Ω n) (mu - 1) (1/3) f →
      Gm (extS268 k (KWReal196.cutR halfSpace χ (KWHalfA302.nearSrc cut n f))) ∈ HmuS1 k mu

/-- 302 row (HalfA302.lean:61-70 with `HmuS_sub` replaced): `HalfAt` for the near piece from `NearGainS1`
and the box binder alone (no `BProp268` realization clause needed). -/
theorem row302_halfAt_S1 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point)
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) (χ : Point → ℝ)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (hG : NearGainS1 k Lm Gm cut χ (-1 + nu/2) Ω N) (hbox : ∀ n < N, Ω n ⊆ Q0box k) :
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfA302.A302 k Lm Gm cut χ) := by
  intro n hn mu h1 h2 f hs hf
  exact KWGain214.weightedHolder_eqOn (KWHalfA302.A302_eqOn hP1 k Lm Gm cut hU n mu f)
    (hmuS1_weightedHolder (hP1 (n + 1)).1 ((hP2 n).trans (hbox n hn)) (hG n hn mu h1 h2 f hs hf))

end KWOneSided419R
