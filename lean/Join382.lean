import First382
import HremLocal363
import Split310
import Bind321
import HGL276
import HalfA302
import RGainAt304
/-! Job 382 (ORDINARY-HORD-LOCAL-JOIN-Lean), card (b)-(c).

Every existential binder of a `ResidualsAt` conjunct is bound to a named concrete object (L-1ac268f4a942):
`Gt := KWMW248.Gt (D268 k Lm Gm)`, `R1t := KWMW248.R1t (D268 k Lm Gm)` (forced by both `KWHGL276.hgl_D268` and
`KWRGainAt304.rgainAt_D268S`), `A χ := KWHalfA302.A302 k Lm Gm cut χ`, `B χ := KWHalfB303.Brem k Lm Gm χ rho`,
with `cut n p := g ((c n).chi p)` and `rho := KWHremLocal363.remCut g (fun n => (c n).chi)` built from the OCI P3
cutoff family `c` INSIDE the theorem (363 (b)). `SplitAt` is discharged by accepted 310 `hsplit_A302` (363 review F1).
The chart index `k` (and `Lm`, `Gm`) is chosen AFTER `Qstar, Ω, N, c` (363 review F3 / [P-Q] shape).
The profile `g : ℝ → ℝ` is a free binder: "g = 204 S4 profile" is carried as a WRITTEN named condition (no pinned
Lean definition of the 204 profile exists in the closure).

* `hORD_join_generic`: generic `Lm`; named inputs GLAt (D268), HalfAt (A302), RGainAt (R1t D268), HremLocal.
* `hORD_join_L0`: `Lm := KWL0321.PhysLm0 k`; GLAt is DISCHARGED from the box clause and P1 by accepted 276
  `hgl_D268` + 321 `seam_L0_P1`; named inputs: box, HalfAt (A302), RGainAt, HremLocal.
* `hORD_join_leaves`: form `hORD_join_L0` with HalfAt/RGainAt/HremLocal fed from 362's `Leaves362` at the built
  cut (302 `halfAt_A`, 304 `rgainAt_D268S`, and the (a) identity `First382.hremLocal_of_Leaves362`).
* `hORD_join_leaves_allk`: the same with the box discharged by 321 `box_of_P1` (for every box-admissible `k`). -/
noncomputable section
open Set

namespace KWHordJoin382
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWHremLocal363

/-- The four supplier conclusions of the join at one datum, every half bound to its concrete object. -/
def SuppliersAt (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N k : ℕ)
    (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (g : ℝ → ℝ) (c : ℕ → Point → ℝ) : Prop :=
  KWFinal233.GLAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) (KWMW248.R1t (D268 k Lm Gm)) ∧
  (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfA302.A302 k Lm Gm (fun n p => g (c n p)) χ) ∧
    KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k Lm Gm)) χ) ∧
  HremLocal k Lm Gm nu Qstar Ω N (remCut g c)

/-- One `nu`: OCI `OrdinaryCalculus nu` from `SuppliersAt` with `k Lm Gm` inside `∀ Qstar Ω N c`. -/
theorem ordinaryCalculus_join (nu : ℝ) (g : ℝ → ℝ)
    (hres : 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ∃ (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k),
          SuppliersAt nu Qstar Ω N k Lm Gm g (fun n => (c n).chi)) :
    KWA3OrdinaryCalculusImport.OrdinaryCalculus nu := by
  intro h0 h1 Qstar hQ Ω N hP1 hP2 hP3
  choose c hc using hP3
  obtain ⟨k, Lm, Gm, hGL, hA, hL⟩ := hres h0 h1 Qstar hQ Ω N hP1 hP2 c hc
  exact final233_local nu k Lm Gm Qstar hQ Ω N hP1 hP2 (KWMW248.R1t (D268 k Lm Gm))
    (remCut g (fun n => (c n).chi)) hGL (KWHalfA302.A302 k Lm Gm (fun n p => g ((c n).chi p)))
    (KWSplit310.hsplit_A302 nu Qstar Ω N hP1 k Lm Gm (fun n p => g ((c n).chi p)))
    (fun χ hU => (hA χ hU).1) hL (fun χ hU => (hA χ hU).2)

/-- (c) generic `Lm`: `∀ nu, OrdinaryCalculus nu`. -/
theorem hORD_join_generic (g : ℝ → ℝ)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ∃ (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k),
          SuppliersAt nu Qstar Ω N k Lm Gm g (fun n => (c n).chi)) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  fun nu => ordinaryCalculus_join nu g (hres nu)

/-- The join inputs at `Lm := PhysLm0 k` after GLAt is discharged: box, HalfAt (A302), RGainAt, HremLocal. -/
def L0InputsAt (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N k : ℕ)
    (Gm : MSource k →ₗ[ℝ] MState k) (g : ℝ → ℝ) (c : ℕ → Point → ℝ) : Prop :=
  (∀ n < N, Ω n ⊆ Q0box k) ∧
  (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
    KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfA302.A302 k (PhysLm0 k) Gm (fun n p => g (c n p)) χ) ∧
    KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k (PhysLm0 k) Gm)) χ) ∧
  HremLocal k (PhysLm0 k) Gm nu Qstar Ω N (remCut g c)

theorem suppliersAt_of_L0 {nu : ℝ} {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    {N k : ℕ} {Gm : MSource k →ₗ[ℝ] MState k} {g : ℝ → ℝ} {c : ℕ → Point → ℝ} (hP1 : KWFinal233.P1 Qstar Ω)
    (h : L0InputsAt nu Qstar Ω N k Gm g c) : SuppliersAt nu Qstar Ω N k (PhysLm0 k) Gm g c :=
  ⟨KWHGL276.hgl_D268 k (PhysLm0 k) Gm _ Ω N h.1 (KWL0321Bind.seam_L0_P1 Qstar Ω N k hP1 h.1 Gm _), h.2.1, h.2.2⟩

/-- (c) at `Lm := PhysLm0 k`, GLAt discharged. -/
theorem hORD_join_L0 (g : ℝ → ℝ)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ∃ (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k), L0InputsAt nu Qstar Ω N k Gm g (fun n => (c n).chi)) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  hORD_join_generic g (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc => by
    obtain ⟨k, Gm, h⟩ := hres nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc
    exact ⟨k, PhysLm0 k, Gm, suppliersAt_of_L0 hP1 h⟩)

/-- 362's five leaves at the built cut give the HalfAt/RGainAt/HremLocal inputs (box supplied separately). -/
theorem l0Inputs_of_Leaves362 {nu : ℝ} {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    {N k : ℕ} {Gm : MSource k →ₗ[ℝ] MState k} {g : ℝ → ℝ} {c : ℕ → Point → ℝ} (hP1 : KWFinal233.P1 Qstar Ω)
    (hbox : ∀ n < N, Ω n ⊆ Q0box k)
    (h : KWL0Block362.Leaves362 nu Qstar Ω N k Gm (fun n p => g (c n p))) :
    L0InputsAt nu Qstar Ω N k Gm g c :=
  ⟨hbox, fun χ hU => ⟨KWHalfA302.halfAt_A nu Qstar Ω N hP1 k (PhysLm0 k) Gm _ χ hU (h.2.2.2.1 χ hU) h.2.1,
    KWRGainAt304.rgainAt_D268S nu k (PhysLm0 k) Gm N hP1 hU h.1 h.2.1 h.2.2.1⟩,
    hremLocal_of_Leaves362 h⟩

/-- (c) leaves form: named residuals MWHypS, BProp268, ExtSeam268, NearGainS, HremLocal (= 362's `Leaves362`
at `cut := g ∘ c.chi`), the box, P-INST (`∃ k Gm`) and the free profile `g`. -/
theorem hORD_join_leaves (g : ℝ → ℝ)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ∃ (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k), (∀ n < N, Ω n ⊆ Q0box k) ∧
          KWL0Block362.Leaves362 nu Qstar Ω N k Gm (fun n p => g ((c n).chi p))) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  hORD_join_L0 g (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc => by
    obtain ⟨k, Gm, hbox, h⟩ := hres nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc
    exact ⟨k, Gm, l0Inputs_of_Leaves362 hP1 hbox h⟩)

/-- (c') box discharged by 321 `box_of_P1`: a supplier must give `Gm` and the leaves for EVERY box-admissible `k`. -/
theorem hORD_join_leaves_allk (g : ℝ → ℝ)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n + 1)) (1/3),
        (∀ n, CutoffP3 Qstar (c n).chi) →
        ∀ k : ℕ, (∀ n, Ω n ⊆ Q0box k) →
          ∃ Gm : MSource k →ₗ[ℝ] MState k, KWL0Block362.Leaves362 nu Qstar Ω N k Gm (fun n p => g ((c n).chi p))) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  hORD_join_leaves g (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc => by
    obtain ⟨k, hk⟩ := KWL0321Bind.box_of_P1 Qstar hQ Ω hP1
    obtain ⟨Gm, h⟩ := hres nu h0 h1 Qstar hQ Ω N hP1 hP2 c hc k hk
    exact ⟨k, Gm, fun n _ => hk n, h⟩)

end KWHordJoin382
