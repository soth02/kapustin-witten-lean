import Rows419
import Join382
/-! Review 419 (review-owned, not part of the submission). Card (d) row for the 382 join, compiled on the
primed carriers: 382 review `Leaves4` with `MWHypS -> MWHypS1`, `BProp268 -> its clause 1`,
`NearGainS -> NearGainS1` (Rows419) and the carrier-free Brem leaf unchanged, joined through accepted
`KWHordJoin382.hORD_join_L0` (Join382.lean:81) with the box discharged by 321 `box_of_P1`. -/
noncomputable section
open Set

namespace KWOneSided419Rev
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWHremLocal363
open KWOneSided419 KWOneSided419R

/-- Primed four leaves. -/
def Leaves4S1 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N k : ℕ)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) : Prop :=
  MWHypS1 k (PhysLm0 k) Gm (-1 + nu/2) ∧
  (∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) (-1 + nu/2) w →
    (D268 k (PhysLm0 k) Gm).ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈
      Xlam k (-1 + nu/2)) ∧
  (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    NearGainS1 k (PhysLm0 k) Gm cut χ (-1 + nu/2) Ω N) ∧
  (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k (PhysLm0 k) Gm χ (KWSplit310.remCut cut)))

/-- Primed leaves + box + P1 + nesting give 382's `L0InputsAt` (RGainAt via 248 `hop_of_model` on the primed
carriers and 419 `bpropS1_of_clause1`; HalfAt A via 419 `row302_halfAt_S1`). -/
theorem l0Inputs_of_Leaves4S1 {nu : ℝ} {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    {N k : ℕ} {Gm : MSource k →ₗ[ℝ] MState k} {g : ℝ → ℝ} {c : ℕ → Point → ℝ} (hP1 : KWFinal233.P1 Qstar Ω)
    (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n) (hbox : ∀ n < N, Ω n ⊆ Q0box k)
    (h : Leaves4S1 nu Qstar Ω N k Gm (fun n p => g (c n p))) :
    KWHordJoin382.L0InputsAt nu Qstar Ω N k Gm g c :=
  ⟨hbox, fun χ hU => ⟨row302_halfAt_S1 nu Qstar Ω N hP1 hP2 k (PhysLm0 k) Gm _ χ hU (h.2.2.1 χ hU) hbox,
    KWRGain238.rgainAt_of_op _ N hP1 _ hU
      (KWMW248.hop_of_model (D268 k (PhysLm0 k) Gm) _ Ω N (XlamS1 k _) (KsetS1 k (PhysLm0 k) _) (HmuS1 k) h.1
        (bpropS1_of_clause1 k (PhysLm0 k) Gm _ Ω N h.2.1 hbox hP2 (fun n => (hP1 n).1)))⟩,
    h.2.2.2⟩

/-- R1' on the primed carriers: for every box-admissible `k` some `Gm` with the primed leaves gives hORD. -/
theorem hORD_join_leaves4S1_allk (g : ℝ → ℝ)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ∀ k : ℕ, (∀ n, Ω n ⊆ Q0box k) →
          ∃ Gm : MSource k →ₗ[ℝ] MState k, Leaves4S1 nu Qstar Ω N k Gm (fun n p => g ((c n).chi p))) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  KWHordJoin382.hORD_join_L0 g (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc => by
    obtain ⟨k, hk⟩ := KWL0321Bind.box_of_P1 Qstar hQ Ω hP1
    obtain ⟨Gm, h⟩ := hres nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc k hk
    exact ⟨k, Gm, l0Inputs_of_Leaves4S1 hP1 hP2 (fun n _ => hk n) h⟩)

end KWOneSided419Rev
