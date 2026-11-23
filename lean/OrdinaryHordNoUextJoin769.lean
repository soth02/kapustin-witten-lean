import OrdinaryHordUextMembership766
set_option autoImplicit false
noncomputable section
open Set
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWHremLocal363
open KWOneSided419
open KWGmZero
namespace OrdinaryHordNoUextJoin769

/-- hORD from the zero-profile residual without its U-EXT clause: ZeroJoin353's `hres0` with the
third conjunct deleted, the other three clauses and the `Gm` binder order unchanged. -/
theorem hORD_of_zeroProfile_noUEXT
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
          (∀ chi, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) chi →
            ∀ n < N, ∀ mu : ℝ, -1 + nu/2 < mu → mu < 1 →
            ∀ f : Source, SupportedInHalfSpace (Om n) f →
              KWA3HolderSpace.WeightedHolderOn (Om n) (mu - 1) (1/3) f →
              KWA3HolderSpace.WeightedHolderOn (Om (n + 1)) mu (1/3)
                (T268 k (Gm (extS268 k (KWReal196.cutR halfSpace chi f)))))) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu := by
  apply hORD_of_zeroProfile
  intro nu h0 h1 Qstar hQ Om N hP1 hP2 c hc k hk
  obtain ⟨Gm, hreg, hMW, hpatch⟩ := hres0 nu h0 h1 Qstar hQ Om N hP1 hP2 c hc k hk
  exact ⟨Gm, hreg, hMW,
    fun n _ w hw => OrdinaryHordUextMembership766.uext_ext268_mem_Xlam k (-1 + nu/2) (Om n) w (hP1 n).1 hw,
    hpatch⟩

end OrdinaryHordNoUextJoin769
