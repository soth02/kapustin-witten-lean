import Seam272
/-! Job 303: ORDINARY-HALFAT-B-MWHYPS-Lean.
HalfAt for the remote piece `B` of the D268 green map (204 S4), from `KWMW272.MWHypS`.

`Brem k Lm Gm χ rho n mu f := Gt (D268 k Lm Gm) (cutR halfSpace χ (rho n • f))` is the D268 green map
`KWReal196.green halfSpace χ Gt = mulR χ ∘ Gt ∘ cutR halfSpace χ` without its outer cutoff, applied to the
remote-cut source `rho n • f` (204 S4: `B := T s(G[f_rem])`, `f_rem = (1 - g∘c_n.chi) f`; the remote
cutoff `rho n` is a binder: `c_n` comes from OCI P3, which `ResidualsAt` does not carry).

Load-bearing chain (typed layer `halfAt_of_MW`, any `KWMW248.ModelMaps`):
  remote model image `Gm (extS (cutR χ (rho n • f)))` = `R1m D y` with `y ∈ Xlam`   [RemoteR1, named Prop]
  → `R1m D y ∈ K`                                                                    [MWHyp clause 1]
  → `∈ H mu`                                                                         [MWHyp clause 2]
  → `WeightedHolderOn (Ω (n+1)) mu (1/3) (T _)`                                      [BProp clause 2]
At D268 the carriers are the seam-aware `XlamS`, `KsetS`, `HmuS` of `MWHypS`; the realization clause is
derived from the listed residual `BProp268` through `KWMW272.HmuS_sub`. -/
noncomputable section
open Set

namespace KWHalfB303
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268

section Typed
variable {M MS : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup MS] [Module ℝ MS]

/-- The remote piece of the green map for model maps `D` (no outer cutoff). -/
noncomputable def BremD (D : KWMW248.ModelMaps M MS) (χ : Point → ℝ) (rho : ℕ → Point → ℝ) :
    ℕ → ℝ → Source → StateField :=
  fun n _mu f => KWMW248.Gt D (KWReal196.cutR halfSpace χ (fun p => rho n p • f p))

/-- Realization clause (= clause 2 of `KWMW248.BProp`): `T` maps `H mu` into `WeightedHolderOn (Ω (n+1)) mu (1/3)`. -/
def RealizeH (D : KWMW248.ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (H : ℝ → Set M) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ x ∈ H mu,
    KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) (D.T x)

/-- NEW named bridge Prop (the 204 S4 / 199 CONT content in MW form): on HalfAt domain data the remote
model image is a smoothing-remainder image `R1~ y` of some `y ∈ X_lam`. Own formulation; no pinned source
states it (see RESULT residual table). -/
def RemoteR1 (D : KWMW248.ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (Xlam : Set M)
    (χ : Point → ℝ) (rho : ℕ → Point → ℝ) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (Ω n) f → KWA3HolderSpace.WeightedHolderOn (Ω n) (mu - 1) (1/3) f →
      ∃ y ∈ Xlam, D.Gm (D.extS (KWReal196.cutR halfSpace χ (fun p => rho n p • f p))) = KWMW248.R1m D y

theorem realizeH_of_BProp (D : KWMW248.ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (Xlam : Set M) (H : ℝ → Set M) (h : KWMW248.BProp D lam Ω N Xlam H) : RealizeH D lam Ω N H :=
  h.2

/-- Typed-layer core: HalfAt for the remote piece from MWHyp, the realization clause and RemoteR1. -/
theorem halfAt_of_MW (D : KWMW248.ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (Xlam K : Set M) (H : ℝ → Set M) (χ : Point → ℝ) (rho : ℕ → Point → ℝ)
    (hMW : KWMW248.MWHyp D lam Xlam K H) (hT : RealizeH D lam Ω N H)
    (hR : RemoteR1 D lam Ω N Xlam χ rho) :
    KWFinal233.HalfAt lam Ω N (BremD D χ rho) := by
  intro n hn mu h1 h2 f hs hw
  obtain ⟨y, hy, he⟩ := hR n hn mu h1 h2 f hs hw
  show KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3)
    (D.T (D.Gm (D.extS (KWReal196.cutR halfSpace χ (fun p => rho n p • f p)))))
  rw [he]
  exact hT n hn mu h1 h2 _ (hMW.2 mu h1 h2 (hMW.1 y hy))

end Typed

/-- The remote piece at D268. -/
noncomputable def Brem (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (χ : Point → ℝ) (rho : ℕ → Point → ℝ) : ℕ → ℝ → Source → StateField :=
  BremD (D268 k Lm Gm) χ rho

/-- `RemoteR1` at D268 on the seam-aware carrier `XlamS`. -/
def RemoteR1S (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (χ : Point → ℝ) (rho : ℕ → Point → ℝ) : Prop :=
  RemoteR1 (D268 k Lm Gm) lam Ω N (KWMW272.XlamS k lam) χ rho

/-- `BProp268` (listed residual, 268/272 REVIEW) gives the realization clause on the seam-aware `HmuS`. -/
theorem realizeHS_of_BProp268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (h : BProp268 k Lm Gm lam Ω N) :
    RealizeH (D268 k Lm Gm) lam Ω N (KWMW272.HmuS k) :=
  fun n hn mu h1 h2 x hx => h.2 n hn mu h1 h2 x (KWMW272.HmuS_sub k mu hx)

/-- PRIMARY (i-): HalfAt for the remote piece B at D268 from MWHypS, BProp268 and the bridge RemoteR1S. -/
theorem halfAtB_D268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (nu : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (χ : Point → ℝ) (rho : ℕ → Point → ℝ)
    (hMW : KWMW272.MWHypS k Lm Gm (-1 + nu/2)) (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N)
    (hR : RemoteR1S k Lm Gm (-1 + nu/2) Ω N χ rho) :
    KWFinal233.HalfAt (-1 + nu/2) Ω N (Brem k Lm Gm χ rho) :=
  halfAt_of_MW (D268 k Lm Gm) (-1 + nu/2) Ω N _ _ _ χ rho hMW
    (realizeHS_of_BProp268 k Lm Gm _ Ω N hB) hR

/-- The `hrem` binder shape of `KWFinal233.final233` / `ResidualsAt` (Final233.lean:74-75, 97-98) for the
family `B χ := Brem k Lm Gm χ rho`. -/
theorem hrem_D268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (nu : ℝ)
    (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ) (rho : ℕ → Point → ℝ)
    (hMW : KWMW272.MWHypS k Lm Gm (-1 + nu/2)) (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N)
    (hR : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      RemoteR1S k Lm Gm (-1 + nu/2) Ω N χ rho) :
    ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.HalfAt (-1 + nu/2) Ω N (Brem k Lm Gm χ rho) :=
  fun χ hU => halfAtB_D268 k Lm Gm nu Ω N χ rho hMW hB (hR χ hU)

/-- Strength of the bridge (faithfulness flag): `MWHypS` clause 1 puts every `R1~`-image of `XlamS` into
`KsetS ⊆ ker Lm`, so `RemoteR1S` together with `MWHypS` forces `Lm` to annihilate the remote model image. For an
honest parametrix (`Lm ∘ Gm = I - R2`, 211 IC2; not a Lean object) this says the remote-cut model source is an
`R2`-image, which is not expected for a nonzero remote source. -/
theorem remoteR1S_forces_kernel (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (χ : Point → ℝ) (rho : ℕ → Point → ℝ)
    (hMW : KWMW272.MWHypS k Lm Gm lam) (hR : RemoteR1S k Lm Gm lam Ω N χ rho) :
    ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
      SupportedInHalfSpace (Ω n) f → KWA3HolderSpace.WeightedHolderOn (Ω n) (mu - 1) (1/3) f →
        Lm (Gm (extS268 k (KWReal196.cutR halfSpace χ (fun p => rho n p • f p)))) = 0 := by
  intro n hn mu h1 h2 f hs hw
  obtain ⟨y, hy, he⟩ := hR n hn mu h1 h2 f hs hw
  have hK := (hMW.1 y hy).2
  change Lm (Gm (extS268 k _)) = 0
  change (D268 k Lm Gm).Gm ((D268 k Lm Gm).extS _) = _ at he
  exact (congrArg Lm he).trans hK

/-- Alternative route (successor candidate, no `MWHypS`): the off-diagonal smoothing statement "remote model
image ∈ `HmuS k mu`" (199 CONT in MW form) plus `BProp268` gives the same HalfAt. -/
def RemoteHS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (χ : Point → ℝ) (rho : ℕ → Point → ℝ) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (Ω n) f → KWA3HolderSpace.WeightedHolderOn (Ω n) (mu - 1) (1/3) f →
      Gm (extS268 k (KWReal196.cutR halfSpace χ (fun p => rho n p • f p))) ∈ KWMW272.HmuS k mu

theorem halfAtB_D268_H (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (nu : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (χ : Point → ℝ) (rho : ℕ → Point → ℝ)
    (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N) (hH : RemoteHS k Lm Gm (-1 + nu/2) Ω N χ rho) :
    KWFinal233.HalfAt (-1 + nu/2) Ω N (Brem k Lm Gm χ rho) := by
  intro n hn mu h1 h2 f hs hw
  exact realizeHS_of_BProp268 k Lm Gm _ Ω N hB n hn mu h1 h2 _ (hH n hn mu h1 h2 f hs hw)

end KWHalfB303
