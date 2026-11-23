import HGL276
import Seam272
import Main248

/-! Job 288: ORDINARY-HORD-SEAM-REBIND-Lean. The 276 consumer seam `KWHGL276.CarrierResidualsSeam` carries
`RGainAt` as a bare conjunct; `MWHyp268`/`BProp268` feed it only in the 268/276 residual notes. Here the
`RGainAt` conjunct is replaced by an explicit MW pair `MW k Lm Gm lam ∧ BP k Lm Gm lam Ω N` (template
`CRSMW`), and `RGainAt` is re-derived through the accepted `KWMW248.hop_of_model` and
`KWRGain238.rgainAt_of_op`. Instances: 268 carriers (`CarrierResidualsSeam268`), literal swap
`MWHyp268 -> MWHypS` (`CarrierResidualsSeamLit`), and the 272 carriers (`CarrierResidualsSeam272`,
`MWHypS` with `BPropS`). `Lm`, `Gm` stay binders. -/
noncomputable section
open Set
open scoped Classical

namespace KWHORD288
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWHGL276 KWMW272

/-- 181 (b) at `χ = 1` on the 272 carriers (`XlamS`, `HmuS`), same maps `D268`. -/
noncomputable def BPropS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  KWMW248.BProp (D268 k Lm Gm) lam Ω N (XlamS k lam) (HmuS k)

/-- The one clause of `BPropS` not implied by `BProp268`: extensions of domain data lie in `XlamS`. -/
def ExtXlamS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
    (D268 k Lm Gm).ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ XlamS k lam

/-- Template: `CarrierResidualsSeam` with its `RGainAt` conjunct replaced by an MW pair `MW ∧ BP`. -/
def CRSMW (MW : (k : ℕ) → (MState k →ₗ[ℝ] MSource k) → (MSource k →ₗ[ℝ] MState k) → ℝ → Prop)
    (BP : (k : ℕ) → (MState k →ₗ[ℝ] MSource k) → (MSource k →ₗ[ℝ] MState k) → ℝ → (ℕ → Set Point) → ℕ → Prop) :
    Prop :=
  ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
    IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∃ (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k),
        (∀ n < N, Ω n ⊆ Q0box k) ∧ SeamProp268 k Lm Gm (-1 + nu/2) Ω N ∧
        ∃ A B : (Point → ℝ) → ℕ → ℝ → Source → StateField,
          (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
            KWFinal233.SplitAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) χ (A χ) (B χ) ∧
            KWFinal233.HalfAt (-1 + nu/2) Ω N (A χ) ∧ KWFinal233.HalfAt (-1 + nu/2) Ω N (B χ)) ∧
          MW k Lm Gm (-1 + nu/2) ∧ BP k Lm Gm (-1 + nu/2) Ω N

/-- Reference form: MW-HYP over the 268 carriers. -/
def CarrierResidualsSeam268 : Prop := CRSMW MWHyp268 BProp268

/-- Literal card form: only `MWHyp268 -> MWHypS`; `BProp268` kept. -/
def CarrierResidualsSeamLit : Prop := CRSMW MWHypS BProp268

/-- Rebound form: MW-HYP and 181 (b) both over the 272 carriers. -/
def CarrierResidualsSeam272 : Prop := CRSMW MWHypS BPropS

/-- Any MW pair on matching carriers gives `RGainAt` at every admissible cutoff (248 + 238). -/
theorem rgainAt_of_pair (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point} (N : ℕ)
    (hP1 : KWFinal233.P1 Qstar Ω) (Xl K : Set (MState k)) (H : ℝ → Set (MState k))
    (ha : KWMW248.MWHyp (D268 k Lm Gm) lam Xl K H) (hb : KWMW248.BProp (D268 k Lm Gm) lam Ω N Xl H)
    {χ : Point → ℝ} (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ) :
    KWFinal233.RGainAt lam Ω N (KWMW248.R1t (D268 k Lm Gm)) χ :=
  KWRGain238.rgainAt_of_op lam N hP1 _ hU (KWMW248.hop_of_model _ lam Ω N Xl K H ha hb)

/-- Main step: the 272-carrier form implies the accepted 276 consumer seam. -/
theorem seam_of_272 (h : CarrierResidualsSeam272) : CarrierResidualsSeam :=
  fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, Lm, Gm, hsupp, hseam, A, B, hsh, ha, hb⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
    exact ⟨k, Lm, Gm, hsupp, hseam, A, B, fun χ hU =>
      ⟨(hsh χ hU).1, (hsh χ hU).2.1, (hsh χ hU).2.2,
        rgainAt_of_pair k Lm Gm _ N hP1 _ _ _ ha hb hU⟩⟩

/-- PRIMARY: hORD with MW-HYP bound over `MWHypS` (and 181 (b) over the 272 carriers). -/
theorem hORD_of_seam272 (h : CarrierResidualsSeam272) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  hORD_of_seam (seam_of_272 h)

/-- Reference twin on the 268 carriers (same proof, other carriers). -/
theorem seam_of_268 (h : CarrierResidualsSeam268) : CarrierResidualsSeam :=
  fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, Lm, Gm, hsupp, hseam, A, B, hsh, ha, hb⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
    exact ⟨k, Lm, Gm, hsupp, hseam, A, B, fun χ hU =>
      ⟨(hsh χ hU).1, (hsh χ hU).2.1, (hsh χ hU).2.2,
        rgainAt_of_pair k Lm Gm _ N hP1 _ _ _ ha hb hU⟩⟩

/-- 181 (b) decomposition: `BPropS` = `ExtXlamS` + the `H_μ` clause, which `BProp268` supplies via `HmuS_sub`. -/
theorem bpropS_of (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hb : BProp268 k Lm Gm lam Ω N) (hx : ExtXlamS k Lm Gm lam Ω N) :
    BPropS k Lm Gm lam Ω N :=
  ⟨hx, fun n hn mu h1 h2 x hxS => hb.2 n hn mu h1 h2 x (HmuS_sub k mu hxS)⟩

theorem extXlamS_of_bpropS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hb : BPropS k Lm Gm lam Ω N) : ExtXlamS k Lm Gm lam Ω N := hb.1

/-- (i-) form: the literal swap plus the one named Prop `ExtXlamS` gives the 272 form. -/
theorem seam272_of_lit (h : CRSMW MWHypS (fun k Lm Gm lam Ω N => BProp268 k Lm Gm lam Ω N ∧ ExtXlamS k Lm Gm lam Ω N)) :
    CarrierResidualsSeam272 :=
  fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, Lm, Gm, hsupp, hseam, A, B, hsh, ha, hb, hx⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
    exact ⟨k, Lm, Gm, hsupp, hseam, A, B, hsh, ha, bpropS_of k Lm Gm _ Ω N hb hx⟩

theorem hORD_of_lit (h : CRSMW MWHypS (fun k Lm Gm lam Ω N => BProp268 k Lm Gm lam Ω N ∧ ExtXlamS k Lm Gm lam Ω N)) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  hORD_of_seam272 (seam272_of_lit h)

end KWHORD288

namespace KWHORD288Controls
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWHGL276 KWMW272 KWHORD288

/-- C1 (binder identity, definitional): the three forms are one template at different MW/BP slots. -/
theorem c1_268 : CarrierResidualsSeam268 = CRSMW MWHyp268 BProp268 := rfl
theorem c1_lit : CarrierResidualsSeamLit = CRSMW MWHypS BProp268 := rfl
theorem c1_272 : CarrierResidualsSeam272 = CRSMW MWHypS BPropS := rfl
/-- C1: `MWHypS` is `MWHyp268`'s 248 body with the three carriers swapped, maps `D268` unchanged. -/
theorem c1_mw (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) :
    MWHypS k Lm Gm lam = KWMW248.MWHyp (D268 k Lm Gm) lam (XlamS k lam) (KsetS k Lm lam) (HmuS k) ∧
    MWHyp268 k Lm Gm lam = KWMW248.MWHyp (D268 k Lm Gm) lam (Xlam k lam) (Kset k Lm lam) (Hmu k) := ⟨rfl, rfl⟩
theorem c1_bp (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) :
    BPropS k Lm Gm lam Ω N = KWMW248.BProp (D268 k Lm Gm) lam Ω N (XlamS k lam) (HmuS k) ∧
    BProp268 k Lm Gm lam Ω N = KWMW248.BProp (D268 k Lm Gm) lam Ω N (Xlam k lam) (Hmu k) := ⟨rfl, rfl⟩

/-- C2a (monotonicity gap, compiled negation): `X_λ ⊄ X_λ^S` at `k = 0`, every `λ`, witnessed by the 268 seam
field `u = ext268 0 (cut G)` (an extension image). So `BProp268`'s first clause does not upgrade to `ExtXlamS`
by carrier inclusion; the literal swap needs `ExtXlamS` (named). -/
theorem c2a_Xlam_not_sub (lam : ℝ) : ¬ (Xlam 0 lam ⊆ XlamS 0 lam) :=
  fun h => u_not_XlamS lam (h (KWMW268Seam.u_in_Xlam lam))

theorem c2a_u_is_ext : KWMW268Seam.u = ext268 0 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) KWMW268Seam.G) := rfl

/-- C2b (the other direction is monotone): the `H_μ` clause transfers along `HmuS_sub`. -/
theorem c2b_hmu_mono (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hb : BProp268 k Lm Gm lam Ω N) :
    ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ x ∈ HmuS k mu,
      KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) ((D268 k Lm Gm).T x) :=
  fun n hn mu h1 h2 x hx => hb.2 n hn mu h1 h2 x (HmuS_sub k mu hx)

end KWHORD288Controls
