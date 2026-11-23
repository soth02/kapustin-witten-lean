import Zero353
set_option autoImplicit false
noncomputable section
open Set

namespace KWGmZero
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWHremLocal363
open KWOneSided419

/-- Linearity sends the identically zero near source to the zero cut-carrier member. -/
theorem nearGainCut_zero (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (chi : Point → ℝ) (lam : ℝ)
    (Om : ℕ → Set Point) (N : ℕ) :
    KWCut443.NearGainCut k Lm Gm (fun _ _ => (0 : ℝ)) chi lam Om N := by
  intro n hn mu h1 h2 f hs hf
  have hnear : KWHalfA302.nearSrc (fun _ _ => (0 : ℝ)) n f = 0 := by
    funext p
    simp [KWHalfA302.nearSrc, KWReal196.mulR]
  simpa only [hnear, map_zero] using zero_mem_HmuS1cut k mu

/-- The frozen zero-profile residual supplies the literal all-k hORD consumer.
No inverse, CutReg, MWClause1, energy-extension or patch estimate is constructed here. -/
theorem hORD_of_zeroProfile
    (hres0 : ∀ nu : ℝ, 0 < nu → nu < 1/4 →
      ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Om : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Om →
        (∀ n, Om (n + 1) ⊆ Om n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Om n) (Om (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
      ∀ k : ℕ, (∀ n, Om n ⊆ Q0box k) →
        ∃ Gm : MSource k →ₗ[ℝ] MState k,
          KWCut443.CutReg k (-1 + nu/2) ∧
          KWCut443.MWClause1 k Gm (-1 + nu/2) ∧
          (∀ n < N, ∀ w : Correction,
            OrdinaryDomainData (Om n) (-1 + nu/2) w →
            (D268 k (PhysLm0 k) Gm).ext
              (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈
                Xlam k (-1 + nu/2)) ∧
          (∀ chi, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) chi →
            ∀ n < N, ∀ mu : ℝ, -1 + nu/2 < mu → mu < 1 →
            ∀ f : Source, SupportedInHalfSpace (Om n) f →
              KWA3HolderSpace.WeightedHolderOn (Om n) (mu - 1) (1/3) f →
              KWA3HolderSpace.WeightedHolderOn (Om (n + 1)) mu (1/3)
                (T268 k (Gm (extS268 k (KWReal196.cutR halfSpace chi f)))))) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu := by
  apply KWCut443.hORD_join_cut_allk (fun _ => (0 : ℝ))
  intro nu h0 h1 Qstar hQ Om N hP1 hP2 c hc k hk
  obtain ⟨Gm, hreg, hMW, hext, hpatch⟩ :=
    hres0 nu h0 h1 Qstar hQ Om N hP1 hP2 c hc k hk
  refine ⟨Gm, hreg, hMW, hext, ?_, ?_⟩
  · intro chi hU
    exact nearGainCut_zero k (PhysLm0 k) Gm chi (-1 + nu/2) Om N
  · intro chi hU n hn mu hmu hmu1 f hs hf
    simpa only [KWHalfB303.Brem, KWHalfB303.BremD, KWSplit310.remCut,
      sub_zero, one_smul, KWMW248.Gt, D268, LinearMap.comp_apply] using
      hpatch chi hU n hn mu hmu hmu1 f hs hf

end KWGmZero
