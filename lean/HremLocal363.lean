import Half303
/-! Job 363: ORDINARY-HREMLOCAL-BIND-Lean.

(a) `HremLocal` is the 339 STATEMENT text, transcribed literally; `hremLocal_eq_hrem` shows by `rfl` that it is
the `hrem` binder of `KWFinal233.final233` (Final233.lean:73-74) at `B χ := KWHalfB303.Brem k Lm Gm χ rho`, and
`hremLocal_eq_hrem_D268` that it is the conclusion of `KWHalfB303.hrem_D268` (Half303.lean:96-97).

(b) `ordinaryCalculusLocal`: a new re-export of `KWA3OrdinaryCalculusImport.OrdinaryCalculus nu` whose residual
binder `hres` receives the OCI P3 cutoff family `c` (A3OrdinaryCalculusImport.lean:29-31), so that the remote
cutoff is BUILT inside the theorem as `rho := remCut g (fun n => (c n).chi)`, `rho n = 1 - g ∘ c_n.chi`
(339 SLOTTABLE T7), and the `hrem` slot of `final233` is filled by `HremLocal` at that `rho`. The accepted
`ordinaryCalculus233` discards P3 (`_hP3`, Final233.lean:108); nothing accepted is edited.

`g : ℝ → ℝ` (the profile of 204 S4) and `Lm`, `Gm`, `R1t` stay binders; `Gt := KWMW248.Gt (D268 k Lm Gm)` is the
map whose remote piece `Brem` is. The analytic content of `HremLocal` is a hypothesis (written supplier: 339). -/
noncomputable section
open Set
open scoped ContDiff

namespace KWHremLocal363
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268

/-- (a) 339 STATEMENT (339 STATEMENT.md:6-9), literal body. Owned name. -/
def HremLocal (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (nu : ℝ)
    (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ) (rho : ℕ → Point → ℝ) : Prop :=
  ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k Lm Gm χ rho)

/-- (a) `HremLocal` IS the `hrem` binder type of `final233` (Final233.lean:73-74) at `B := fun χ => Brem … χ rho`. -/
theorem hremLocal_eq_hrem (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (nu : ℝ)
    (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ) (rho : ℕ → Point → ℝ) :
    HremLocal k Lm Gm nu Qstar Ω N rho =
      (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
        KWFinal233.HalfAt (-1 + nu/2) Ω N ((fun χ => KWHalfB303.Brem k Lm Gm χ rho) χ)) := rfl

/-- (a) `HremLocal` is the conclusion of `KWHalfB303.hrem_D268` (Half303.lean:96-97): the accepted theorem's
output is accepted by the `HremLocal` type with no conversion. -/
theorem hremLocal_eq_hrem_D268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (nu : ℝ)
    (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ) (rho : ℕ → Point → ℝ)
    (hMW : KWMW272.MWHypS k Lm Gm (-1 + nu/2)) (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N)
    (hR : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWHalfB303.RemoteR1S k Lm Gm (-1 + nu/2) Ω N χ rho) :
    HremLocal k Lm Gm nu Qstar Ω N rho :=
  KWHalfB303.hrem_D268 k Lm Gm nu Qstar Ω N rho hMW hB hR

/-- (a) Consumer fit: `final233` with its `hrem` slot filled by `HremLocal` (every other binder open). -/
theorem final233_local (nu : ℝ) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (R1t : StateField →ₗ[ℝ] StateField) (rho : ℕ → Point → ℝ)
    (hGL : KWFinal233.GLAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) R1t)
    (A : (Point → ℝ) → ℕ → ℝ → Source → StateField)
    (hsplit : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.SplitAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) χ (A χ) (KWHalfB303.Brem k Lm Gm χ rho))
    (hnear : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.HalfAt (-1 + nu/2) Ω N (A χ))
    (hL : HremLocal k Lm Gm nu Qstar Ω N rho)
    (hrgain : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.RGainAt (-1 + nu/2) Ω N R1t χ) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  KWFinal233.final233 nu Qstar hQ Ω N hP1 hP2 (KWMW248.Gt (D268 k Lm Gm)) R1t hGL A
    (fun χ => KWHalfB303.Brem k Lm Gm χ rho) hsplit hnear hL hrgain

/-- 204 S4 / 339 SLOTTABLE T7: the remote cutoff `rho n = 1 - g ∘ c_n.chi`. -/
noncomputable def remCut (g : ℝ → ℝ) (c : ℕ → Point → ℝ) : ℕ → Point → ℝ := fun n p => 1 - g (c n p)

/-- The OCI P3 clauses on one cutoff function (A3OrdinaryCalculusImport.lean:30-31, literal). -/
def CutoffP3 (Qstar : Set KWTargetApproximation.BoundaryPoint) (chi : Point → ℝ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ HasCompactSupport chi ∧
    tsupport chi ⊆ {p | KWTargetApproximation.boundaryPoint p ∈ Qstar ∧ p 3 ≤ 1}

/-- The residual family at one datum, with the remote piece `Brem … rho` fixed and `hrem` given as `HremLocal`. -/
def ResidualsLocal (nu : ℝ) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (R1t : StateField →ₗ[ℝ] StateField) (Qstar : Set KWTargetApproximation.BoundaryPoint)
    (Ω : ℕ → Set Point) (N : ℕ) (rho : ℕ → Point → ℝ) : Prop :=
  KWFinal233.GLAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) R1t ∧
  (∃ A : (Point → ℝ) → ℕ → ℝ → Source → StateField,
    ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.SplitAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) χ (A χ) (KWHalfB303.Brem k Lm Gm χ rho) ∧
      KWFinal233.HalfAt (-1 + nu/2) Ω N (A χ) ∧ KWFinal233.RGainAt (-1 + nu/2) Ω N R1t χ) ∧
  HremLocal k Lm Gm nu Qstar Ω N rho

/-- (b) New `OrdinaryCalculus` re-export: `hres` receives the OCI P3 cutoff family, `rho` is built from it. -/
theorem ordinaryCalculusLocal (nu : ℝ) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (g : ℝ → ℝ) (R1t : StateField →ₗ[ℝ] StateField)
    (hres : 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ResidualsLocal nu k Lm Gm R1t Qstar Ω N (remCut g (fun n => (c n).chi))) :
    KWA3OrdinaryCalculusImport.OrdinaryCalculus nu := by
  intro h0 h1 Qstar hQ Ω N hP1 hP2 hP3
  choose c hc using hP3
  obtain ⟨hGL, ⟨A, hA⟩, hL⟩ := hres h0 h1 Qstar hQ Ω N hP1 hP2 c hc
  exact final233_local nu k Lm Gm Qstar hQ Ω N hP1 hP2 R1t (remCut g (fun n => (c n).chi)) hGL A
    (fun χ hU => (hA χ hU).1) (fun χ hU => (hA χ hU).2.1) hL (fun χ hU => (hA χ hU).2.2)

/-- (b) The `hORD` form (every `nu`), one `Lm`, `Gm`, `g`, `R1t`. -/
theorem hORDLocal (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (g : ℝ → ℝ) (R1t : StateField →ₗ[ℝ] StateField)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ResidualsLocal nu k Lm Gm R1t Qstar Ω N (remCut g (fun n => (c n).chi))) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  fun nu => ordinaryCalculusLocal nu k Lm Gm g R1t (hres nu)

end KWHremLocal363
