import Review233

/-! Job 238: ORDINARY-RGAIN-ONECHI-Lean.
The written row `remainder_gain` (198 REVIEW.md:29, "remainder_gain (R181 (b) via R191 (d))") is,
by 181 REVIEW.md:26-29, a statement for EVERY pair of ambient C^∞ cutoffs `χ_in`, `χ_out`
and every `w` with `OrdinaryDomainData (Ω n) λ w`. At the constant cutoffs `χ_in = χ_out = 1`
(both C^∞) it is the cutoff-free mapping property `RGainOp` of `u ↦ R1t (1_halfSpace · u)` below.
`rgainAt_of_op` derives `KWFinal233.RGainAt` at every admissible cutoff (in particular at the
`statementU_L9REAL` cutoff `chi0`) from `RGainOp`, using only that such a cutoff is `1` on the patches
(`KWReview233.chi_one`, `KWReview233.cut_indep`). `RGainOp` mentions no cutoff, no `mulR` and no
`remainder`; `rgainOp_iff_const` records transparently that it coincides with `RGainAt` at the
constant cutoff `1`, which is NOT admissible (`UClauses.U4_compact` fails for it). -/
noncomputable section
open Set

namespace KWRGain238
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- Named operator Prop (Lean twin of 181 (b) at `χ_in = χ_out = 1`): the restricted remainder operator
`u ↦ R1t (1_halfSpace · u)` gains weight, mapping weight-`lam` domain data on `Ω n` into
`WeightedHolderOn (Ω (n+1)) mu (1/3)` for every `lam < mu < 1`. -/
noncomputable def RGainOp (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (R1t : StateField →ₗ[ℝ] StateField) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
    KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3)
      (R1t (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)))

/-- Transparency: `RGainOp` is `RGainAt` at the (non-admissible) constant cutoff `1`. -/
theorem rgainOp_iff_const (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (R1t : StateField →ₗ[ℝ] StateField) :
    RGainOp lam Ω N R1t ↔ KWFinal233.RGainAt lam Ω N R1t (fun _ => (1 : ℝ)) := by
  constructor
  · intro h n hn mu h1 h2 w hw
    refine KWReview233.holder_congr (h n hn mu h1 h2 w hw) (fun p _ => ?_)
    simp [KWReal196.remainder, KWReal196.mulR]
  · intro h n hn mu h1 h2 w hw
    refine KWReview233.holder_congr (h n hn mu h1 h2 w hw) (fun p _ => ?_)
    simp [KWReal196.remainder, KWReal196.mulR]

/-- Main step: `RGainOp` gives `RGainAt` at EVERY admissible cutoff on the patch data (P1). -/
theorem rgainAt_of_op (lam : ℝ) {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) {V : Set Point} (R1t : StateField →ₗ[ℝ] StateField)
    {χ : Point → ℝ} (hU : KWUry188.UClauses (KWUry188.Kin Qstar) V χ)
    (hop : RGainOp lam Ω N R1t) : KWFinal233.RGainAt lam Ω N R1t χ := by
  intro n hn mu h1 h2 w hw
  refine KWReview233.holder_congr (hop n hn mu h1 h2 w hw) (fun p hp => ?_)
  have hs := hw.2.1
  simp only [KWReal196.remainder, KWReal196.mulR, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    KWReview233.cut_indep hP1 hU n _ hs, KWReview233.chi_one hP1 hU (n + 1) p hp, one_smul]

/-- The admissible cutoff of `statementU_L9REAL` at `U = univ` (proved, not assumed). -/
noncomputable def chi0 (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar) : Point → ℝ :=
  Classical.choose (KWUry188.statementU_L9REAL Qstar univ hQ isOpen_univ (subset_univ _))

theorem chi0_U (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar) :
    KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) (chi0 Qstar hQ) :=
  Classical.choose_spec (KWUry188.statementU_L9REAL Qstar univ hQ isOpen_univ (subset_univ _))

/-- Primary: `RGainAt` for `R1t` at the `statementU_L9REAL` cutoff `chi0`, from `RGainOp`. -/
theorem rgainAt_chi0 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (R1t : StateField →ₗ[ℝ] StateField)
    (hop : RGainOp (-1 + nu/2) Ω N R1t) :
    KWFinal233.RGainAt (-1 + nu/2) Ω N R1t (chi0 Qstar hQ) :=
  rgainAt_of_op _ N hP1 R1t (chi0_U Qstar hQ) hop

/-- Re-export of `KWReview233.final233_one` with `hrgain` replaced by `hop : RGainOp` (all other binders identical). -/
theorem final238 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hGL : KWFinal233.GLAt (-1 + nu/2) Ω N Gt R1t)
    (χ0 : Point → ℝ) (hU0 : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ0)
    (A B : ℕ → ℝ → Source → StateField)
    (hsplit : KWFinal233.SplitAt (-1 + nu/2) Ω N Gt χ0 A B)
    (hnear : KWFinal233.HalfAt (-1 + nu/2) Ω N A) (hrem : KWFinal233.HalfAt (-1 + nu/2) Ω N B)
    (hop : RGainOp (-1 + nu/2) Ω N R1t) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  KWReview233.final233_one nu Qstar hQ Ω N hP1 hP2 Gt R1t hGL χ0 hU0 A B hsplit hnear hrem
    (rgainAt_of_op _ N hP1 R1t hU0 hop)

/-- Same, with the cutoff fixed to `chi0` (admissibility proved by `chi0_U`, not a binder). -/
theorem final238_chi0 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hGL : KWFinal233.GLAt (-1 + nu/2) Ω N Gt R1t)
    (A B : ℕ → ℝ → Source → StateField)
    (hsplit : KWFinal233.SplitAt (-1 + nu/2) Ω N Gt (chi0 Qstar hQ) A B)
    (hnear : KWFinal233.HalfAt (-1 + nu/2) Ω N A) (hrem : KWFinal233.HalfAt (-1 + nu/2) Ω N B)
    (hop : RGainOp (-1 + nu/2) Ω N R1t) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  final238 nu Qstar hQ Ω N hP1 hP2 Gt R1t hGL (chi0 Qstar hQ) (chi0_U Qstar hQ) A B hsplit hnear hrem hop

end KWRGain238

#print axioms KWRGain238.rgainOp_iff_const
#print axioms KWRGain238.rgainAt_of_op
#print axioms KWRGain238.rgainAt_chi0
#print axioms KWRGain238.final238
#print axioms KWRGain238.final238_chi0
