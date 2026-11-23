import Final233

/-! Reviewer control (review of job 233), owned by the review only.
R1 (chi-independence, L-3dddf7be0846): on the patch data of `final233` (P1, nesting), every
cutoff `χ` with `UClauses (Kin Qstar) V χ` equals 1 on every patch, so `SplitAt` and `RGainAt`
do not depend on which such `χ` is used. Hence the "for every χ" residual binders of `final233`
are equivalent to the same binders at ONE admissible cutoff (`final233_one`): the ∀χ form is
no mathematical strengthening of the single-cutoff written rows. -/
noncomputable section
open Set
namespace KWReview233
open KWTargetPerturbation KWA3OrdinaryParametrix

theorem holder_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set Point}
    {a g : ℝ} {f f' : Point → E} (hf : KWA3HolderSpace.WeightedHolderOn Ω a g f) (h : EqOn f f' Ω) :
    KWA3HolderSpace.WeightedHolderOn Ω a g f' := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  refine ⟨C, hC, fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · simpa [KWA3HolderSpace.normalizedField, h hp] using h1 p hp
  · simpa [KWA3HolderSpace.normalizedField, h hp, h hq] using h2 p hp q hq hd

theorem chi_one {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    {V : Set Point} {χ : Point → ℝ} (hP1 : KWFinal233.P1 Qstar Ω)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) V χ) (n : ℕ) (p : Point) (hp : p ∈ Ω n) :
    χ p = 1 := by
  obtain ⟨W, _, hKW, hχW⟩ := hU.U2_one_near
  have hK : p ∈ KWUry188.Kin Qstar := by
    rw [KWUry188Review.seam_Kin]
    exact ⟨(hP1 n).2.2 p hp, le_of_lt ((hP1 n).1 p hp).1, ((hP1 n).1 p hp).2⟩
  exact hχW (hKW hK)

theorem cut_indep {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qstar : Set KWTargetApproximation.BoundaryPoint}
    {Ω : ℕ → Set Point} {V : Set Point} {χ : Point → ℝ} (hP1 : KWFinal233.P1 Qstar Ω)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) V χ) (n : ℕ) (u : Point → Y)
    (hs : SupportedInHalfSpace (Ω n) u) :
    KWReal196.cutR halfSpace χ u = KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) u :=
  KWReal196.cutR_one_of halfSpace χ u (fun p hp hχ =>
    hs p hp (fun hpn => hχ (chi_one hP1 hU n p hpn)))

theorem rgain_indep (lam : ℝ) {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n) {V : Set Point}
    (R1t : StateField →ₗ[ℝ] StateField) {χ1 χ2 : Point → ℝ}
    (hU1 : KWUry188.UClauses (KWUry188.Kin Qstar) V χ1) (hU2 : KWUry188.UClauses (KWUry188.Kin Qstar) V χ2)
    (h : KWFinal233.RGainAt lam Ω N R1t χ1) : KWFinal233.RGainAt lam Ω N R1t χ2 := by
  intro n hn mu h1 h2 w hw
  refine holder_congr (h n hn mu h1 h2 w hw) (fun p hp => ?_)
  have hs := hw.2.1
  simp only [KWReal196.remainder, KWReal196.mulR, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    cut_indep hP1 hU1 n _ hs, cut_indep hP1 hU2 n _ hs,
    chi_one hP1 hU1 (n + 1) p hp, chi_one hP1 hU2 (n + 1) p hp]

theorem split_indep (lam : ℝ) {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) {V : Set Point}
    (Gt : Source →ₗ[ℝ] StateField) {χ1 χ2 : Point → ℝ} (A B : ℕ → ℝ → Source → StateField)
    (hU1 : KWUry188.UClauses (KWUry188.Kin Qstar) V χ1) (hU2 : KWUry188.UClauses (KWUry188.Kin Qstar) V χ2)
    (h : KWFinal233.SplitAt lam Ω N Gt χ1 A B) : KWFinal233.SplitAt lam Ω N Gt χ2 A B := by
  intro n hn mu h1 h2 f hs hw p hp
  have e := h n hn mu h1 h2 f hs hw hp
  simp only [KWReal196.green, KWReal196.mulR, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    cut_indep hP1 hU1 n _ hs, chi_one hP1 hU1 (n + 1) p hp] at e
  simp only [KWReal196.green, KWReal196.mulR, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    cut_indep hP1 hU2 n _ hs, chi_one hP1 hU2 (n + 1) p hp]
  exact e

/-- `final233` with the gain/remainder residuals at ONE admissible cutoff `χ0` only. -/
theorem final233_one (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hGL : KWFinal233.GLAt (-1 + nu/2) Ω N Gt R1t)
    (χ0 : Point → ℝ) (hU0 : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ0)
    (A B : ℕ → ℝ → Source → StateField)
    (hsplit : KWFinal233.SplitAt (-1 + nu/2) Ω N Gt χ0 A B)
    (hnear : KWFinal233.HalfAt (-1 + nu/2) Ω N A) (hrem : KWFinal233.HalfAt (-1 + nu/2) Ω N B)
    (hrgain : KWFinal233.RGainAt (-1 + nu/2) Ω N R1t χ0) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  KWFinal233.final233 nu Qstar hQ Ω N hP1 hP2 Gt R1t hGL (fun _ => A) (fun _ => B)
    (fun χ hU => split_indep _ N hP1 Gt A B hU0 hU hsplit) (fun _ _ => hnear) (fun _ _ => hrem)
    (fun χ hU => rgain_indep _ N hP1 hP2 R1t hU0 hU hrgain)

/-- R2: the uniform choice of `Gt`, `R1t` in `hORD233` is not forced by the assembly: data-dependent
maps (chosen per `nu`, `Qstar`, `Ω`, `N`) already give the literal `hORD` premise. -/
theorem hORD_dep
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∃ (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField),
          KWFinal233.ResidualsAt nu Gt R1t Qstar Ω N) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu := by
  intro nu h0 h1 Qstar hQ Ω N hP1 hP2 _hP3
  obtain ⟨Gt, R1t, hGL, A, B, hAB⟩ := hres nu h0 h1 Qstar hQ Ω N hP1 hP2
  exact KWFinal233.final233 nu Qstar hQ Ω N hP1 hP2 Gt R1t hGL A B
    (fun χ hU => (hAB χ hU).1) (fun χ hU => (hAB χ hU).2.1)
    (fun χ hU => (hAB χ hU).2.2.1) (fun χ hU => (hAB χ hU).2.2.2)

end KWReview233

#print axioms KWReview233.final233_one
#print axioms KWReview233.hORD_dep
