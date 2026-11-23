import Read443
set_option autoImplicit false
noncomputable section
open Set

namespace KWCut443
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419

/-- 303 row (Half303.lean:77-78): the realization premise `RealizeH` holds outright on `HmuS1cut`. -/
theorem row303_realizeH_cut (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Om : ℕ → Set Point) (N : ℕ) (hbox : ∀ n < N, Om n ⊆ Q0box k) (hP2 : ∀ n, Om (n + 1) ⊆ Om n)
    (hH : ∀ n, KWA3HolderSpace.HeightPatch (Om n)) :
    KWHalfB303.RealizeH (D268 k Lm Gm) lam Om N (HmuS1cut k) :=
  fun n hn _ _ _ _ hx => hmuS1cut_weightedHolder (hH (n + 1)) ((hP2 n).trans (hbox n hn)) hx

/-- 302's `NearGainS` with the target carrier `HmuS` replaced by `HmuS1cut` (nothing else changed). -/
noncomputable def NearGainCut (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (chi : Point → ℝ) (lam : ℝ) (Om : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (Om n) f → KWA3HolderSpace.WeightedHolderOn (Om n) (mu - 1) (1/3) f →
      Gm (extS268 k (KWReal196.cutR halfSpace chi (KWHalfA302.nearSrc cut n f))) ∈ HmuS1cut k mu

/-- 302 row (HalfA302.lean:61-70 with `HmuS_sub` replaced): `HalfAt` for the near piece from `NearGainCut`
and the box binder alone (no `BProp268` realization clause needed). -/
theorem row302_halfAt_cut (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Om : ℕ → Set Point)
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Om) (hP2 : ∀ n, Om (n + 1) ⊆ Om n) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) (chi : Point → ℝ)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) chi)
    (hG : NearGainCut k Lm Gm cut chi (-1 + nu/2) Om N) (hbox : ∀ n < N, Om n ⊆ Q0box k) :
    KWFinal233.HalfAt (-1 + nu/2) Om N (KWHalfA302.A302 k Lm Gm cut chi) := by
  intro n hn mu h1 h2 f hs hf
  exact KWGain214.weightedHolder_eqOn (KWHalfA302.A302_eqOn hP1 k Lm Gm cut hU n mu f)
    (hmuS1cut_weightedHolder (hP1 (n + 1)).1 ((hP2 n).trans (hbox n hn)) (hG n hn mu h1 h2 f hs hf))

end KWCut443
