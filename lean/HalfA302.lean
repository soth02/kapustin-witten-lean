import Seam272
import HGL276
import Gain214
/-! Job 302: ORDINARY-HALFAT-A-MWHYPS-Lean.
`A302 k Lm Gm cut χ n mu f` = the green map of `D268 k Lm Gm` (Final233 / Real196 `green`) applied to the
near-cut source `cut n • f` (204 S3: `A := T s(G[f_near])`, `f_near = (g ∘ c_n.chi) f`; the P3 cutoff
`cut` stays a binder, as in the OCI where P3 is not used by `final233`).
`HalfAt` for `A302` follows from ONE new named estimate `NearGainS` (the near-half mapping of 204 S3 /
R198:34: `G~` sends the extended near source into `HmuS k mu`) and the existing residual `BProp268`
(its realization clause), with `χ = 1` on `Ω (n+1)` derived from UClauses U2 and OCI P1.
`MWHypS` (Seam272:39) constrains `Gm` only through `Gm ∘ Lm` (`mwhyps_congr`); it is not used. -/
noncomputable section
open Set

namespace KWHalfA302
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268

/-- Near cutoff of the source at step `n` (`f ↦ cut n • f`). -/
noncomputable def nearSrc (cut : ℕ → Point → ℝ) (n : ℕ) : Source →ₗ[ℝ] Source :=
  KWReal196.mulR (cut n)

/-- The near piece: green map of `D268 k Lm Gm` on the near-cut source (the index `mu` is unused). -/
noncomputable def A302 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (χ : Point → ℝ) : ℕ → ℝ → Source → StateField :=
  fun n _mu f => KWReal196.green halfSpace χ (KWMW248.Gt (D268 k Lm Gm)) (nearSrc cut n f)

/-- New named estimate (204 S3 near half, R198:34 "s(G[f_near]) is the H_μ representative"), on the
seam-aware carrier `HmuS`: `G~` maps the extended near source into `HmuS k mu`. -/
def NearGainS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (χ : Point → ℝ) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (Ω n) f → KWA3HolderSpace.WeightedHolderOn (Ω n) (mu - 1) (1/3) f →
      Gm (extS268 k (KWReal196.cutR halfSpace χ (nearSrc cut n f))) ∈ KWMW272.HmuS k mu

/-- S1 (Ch1): `χ = 1` on `Ω (n+1)` from UClauses U2 and OCI P1. -/
theorem chi_one {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (hP1 : KWFinal233.P1 Qstar Ω) {χ : Point → ℝ}
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ) (m : ℕ) {p : Point}
    (hp : p ∈ Ω m) : χ p = 1 := by
  obtain ⟨W, _, hKW, hχW⟩ := hU.U2_one_near
  have hpK : p ∈ KWUry188.Kin Qstar := by
    rw [KWUry188Review.seam_Kin]
    exact ⟨(hP1 m).2.2 p hp, le_of_lt ((hP1 m).1 p hp).1, ((hP1 m).1 p hp).2⟩
  exact hχW (hKW hpK)

/-- Pointwise: on `Ω (n+1)` the near piece is the realization of `G~` on the extended near source. -/
theorem A302_eqOn {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) {χ : Point → ℝ}
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ) (n : ℕ) (mu : ℝ) (f : Source) :
    EqOn (A302 k Lm Gm cut χ n mu f)
      (T268 k (Gm (extS268 k (KWReal196.cutR halfSpace χ (nearSrc cut n f))))) (Ω (n + 1)) := by
  intro p hp
  have hχ : χ p = 1 := chi_one hP1 hU (n + 1) hp
  show χ p • (KWMW248.Gt (D268 k Lm Gm)) (KWReal196.cutR halfSpace χ (nearSrc cut n f)) p = _
  rw [hχ, one_smul]
  rfl

/-- Sharp form: only the realization clause of `BProp268` (Model248:43-44 at `Hmu k`) is used. -/
theorem halfAt_A_realize (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point)
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) (χ : Point → ℝ)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (hG : NearGainS k Lm Gm cut χ (-1 + nu/2) Ω N)
    (hT : ∀ n < N, ∀ mu : ℝ, -1 + nu/2 < mu → mu < 1 → ∀ x ∈ Hmu k mu,
      KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) (T268 k x)) :
    KWFinal233.HalfAt (-1 + nu/2) Ω N (A302 k Lm Gm cut χ) := by
  intro n hn mu h1 h2 f hs hf
  exact KWGain214.weightedHolder_eqOn (A302_eqOn hP1 k Lm Gm cut hU n mu f)
    (hT n hn mu h1 h2 _ (KWMW272.HmuS_sub k mu (hG n hn mu h1 h2 f hs hf)))

/-- Primary (i-): `HalfAt` for the near piece from `NearGainS` and `BProp268` (no `MWHypS`). -/
theorem halfAt_A (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ)
    (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (χ : Point → ℝ)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (hG : NearGainS k Lm Gm cut χ (-1 + nu/2) Ω N) (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N) :
    KWFinal233.HalfAt (-1 + nu/2) Ω N (A302 k Lm Gm cut χ) :=
  halfAt_A_realize nu Qstar Ω N hP1 k Lm Gm cut χ hU hG hB.2

/-- Card shape: the same conclusion with `MWHypS` also in hand (it is not used: `hMW` is inert). -/
theorem halfAt_A_of_MWHypS (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point)
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) (χ : Point → ℝ)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (_hMW : KWMW272.MWHypS k Lm Gm (-1 + nu/2))
    (hG : NearGainS k Lm Gm cut χ (-1 + nu/2) Ω N) (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N) :
    KWFinal233.HalfAt (-1 + nu/2) Ω N (A302 k Lm Gm cut χ) :=
  halfAt_A nu Qstar Ω N hP1 k Lm Gm cut χ hU hG hB

/-- The consumer's family shape: `hnear` of `final233` for every admissible `χ`. -/
theorem hnear_A (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ)
    (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ)
    (hG : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      NearGainS k Lm Gm cut χ (-1 + nu/2) Ω N)
    (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N) :
    ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.HalfAt (-1 + nu/2) Ω N (A302 k Lm Gm cut χ) :=
  fun χ hU => halfAt_A nu Qstar Ω N hP1 k Lm Gm cut χ hU (hG χ hU) hB

/-- Why `MWHypS` cannot supply `NearGainS`: it depends on `Gm` only through `Gm ∘ Lm`. -/
theorem mwhyps_congr (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm1 Gm2 : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) (h : Gm1.comp Lm = Gm2.comp Lm) :
    KWMW272.MWHypS k Lm Gm1 lam ↔ KWMW272.MWHypS k Lm Gm2 lam := by
  have hR : KWMW248.R1m (D268 k Lm Gm1) = KWMW248.R1m (D268 k Lm Gm2) := by
    show LinearMap.id - Gm1.comp Lm = LinearMap.id - Gm2.comp Lm
    rw [h]
  unfold KWMW272.MWHypS KWMW248.MWHyp
  rw [hR]

/-- At `Lm = 0`, `MWHypS` does not depend on `Gm` at all. -/
theorem mwhyps_Lm_zero (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) :
    KWMW272.MWHypS k 0 Gm lam ↔ KWMW272.MWHypS k 0 0 lam :=
  mwhyps_congr k 0 Gm 0 lam (by rw [LinearMap.comp_zero, LinearMap.comp_zero])

end KWHalfA302
