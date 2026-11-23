import Rows443
set_option autoImplicit false
noncomputable section
open Set

namespace KWCut443
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWHremLocal363
open KWOneSided419

noncomputable def MWClause1 (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) : Prop :=
  ∀ u ∈ XlamS1 k lam, KWMW248.R1m (D268 k (PhysLm0 k) Gm) u ∈ KsetS1 k (PhysLm0 k) lam

/-- The old leaves with clause 2 removed and NearGain restated on the cut carrier. -/
noncomputable def LeavesCut (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Om : ℕ → Set Point) (N k : ℕ)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) : Prop :=
  MWClause1 k Gm (-1 + nu/2) ∧
  (∀ n < N, ∀ w : Correction, OrdinaryDomainData (Om n) (-1 + nu/2) w →
    (D268 k (PhysLm0 k) Gm).ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈
      Xlam k (-1 + nu/2)) ∧
  (∀ chi, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) chi →
    NearGainCut k (PhysLm0 k) Gm cut chi (-1 + nu/2) Om N) ∧
  (∀ chi, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) chi →
    KWFinal233.HalfAt (-1 + nu/2) Om N (KWHalfB303.Brem k (PhysLm0 k) Gm chi (KWSplit310.remCut cut)))

/-- Primed leaves + box + P1 + nesting give 382's `L0InputsAt` (RGainAt via 248 `hop_of_model` on the primed
carriers and 419 `bpropCut_of_clause1`; HalfAt A via 419 `row302_halfAt_cut`). -/
theorem l0Inputs_of_LeavesCut {nu : ℝ} {Qstar : Set KWTargetApproximation.BoundaryPoint} {Om : ℕ → Set Point}
    {N k : ℕ} {Gm : MSource k →ₗ[ℝ] MState k} {g : ℝ → ℝ} {c : ℕ → Point → ℝ} (hP1 : KWFinal233.P1 Qstar Om)
    (hP2 : ∀ n, Om (n + 1) ⊆ Om n) (hbox : ∀ n < N, Om n ⊆ Q0box k)
    (hreg : CutReg k (-1 + nu/2))
    (h : LeavesCut nu Qstar Om N k Gm (fun n p => g (c n p))) :
    KWHordJoin382.L0InputsAt nu Qstar Om N k Gm g c :=
  ⟨hbox, fun chi hU => ⟨row302_halfAt_cut nu Qstar Om N hP1 hP2 k (PhysLm0 k) Gm _ chi hU (h.2.2.1 chi hU) hbox,
    KWRGain238.rgainAt_of_op _ N hP1 _ hU
      (KWMW248.hop_of_model (D268 k (PhysLm0 k) Gm) _ Om N (XlamS1 k _) (KsetS1 k (PhysLm0 k) _) (HmuS1cut k) ⟨h.1, hreg⟩
        (bpropCut_of_clause1 k (PhysLm0 k) Gm _ Om N h.2.1 hbox hP2 (fun n => (hP1 n).1)))⟩,
    h.2.2.2⟩

/-- Cut-carrier consumer, with the original box-admissible quantifier order. -/
theorem hORD_join_cut_allk (g : ℝ → ℝ)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Om : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Om → (∀ n, Om (n + 1) ⊆ Om n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Om n) (Om (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ∀ k : ℕ, (∀ n, Om n ⊆ Q0box k) →
          ∃ Gm : MSource k →ₗ[ℝ] MState k, CutReg k (-1 + nu/2) ∧ LeavesCut nu Qstar Om N k Gm (fun n p => g ((c n).chi p))) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  KWHordJoin382.hORD_join_L0 g (fun nu h0 h1 Qstar hQ Om N hP1 hP2 c hc => by
    obtain ⟨k, hk⟩ := KWL0321Bind.box_of_P1 Qstar hQ Om hP1
    obtain ⟨Gm, hreg, h⟩ := hres nu h0 h1 Qstar hQ Om N hP1 hP2 c hc k hk
    exact ⟨k, Gm, l0Inputs_of_LeavesCut hP1 hP2 (fun n _ => hk n) hreg h⟩)

end KWCut443
