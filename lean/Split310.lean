import HalfA302
import Half303
/-! Job 310: ORDINARY-SPLITAT-MWHYPS-Lean with the accepted near piece.
`SplitAt` (Final233:31-35) at `Gt := KWMW248.Gt (D268 k Lm Gm)` with
`A := KWHalfA302.A302 k Lm Gm cut χ` (the accepted near piece, same `cut`) and
`B := KWHalfB303.Brem k Lm Gm χ (remCut cut)` (the accepted remote piece, `rho n := 1 - cut n`).
Mechanism (204 S1 linearity): `f = cut n • f + (1 - cut n) • f`, so, everywhere,
`green f = A302 f + χ • Brem f` (`green_eq`); on `Ω (n+1)`, `χ = 1` (`KWHalfA302.chi_one`, from OCI P1 and
UClauses U2) removes the outer cutoff.  No property of `Lm`, `Gm` is used; `MWHypS` is not needed. -/
noncomputable section
open Set

namespace KWSplit310
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWHalfA302

/-- The remote cutoff complementary to the near cutoff `cut` (204 S4 `1 - g ∘ c_n.chi`). -/
noncomputable def remCut (cut : ℕ → Point → ℝ) : ℕ → Point → ℝ := fun n p => 1 - cut n p

/-- Source split (204 S1): near-cut plus remote-cut source. -/
theorem src_split (cut : ℕ → Point → ℝ) (n : ℕ) (f : Source) :
    f = nearSrc cut n f + (fun p => remCut cut n p • f p) := by
  funext p
  show f p = cut n p • f p + (1 - cut n p) • f p
  rw [sub_smul, one_smul]
  abel

/-- Everywhere: the D268 green map is the near piece plus the outer-cut remote piece. -/
theorem green_eq (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (χ : Point → ℝ) (n : ℕ) (mu : ℝ) (f : Source) :
    KWReal196.green halfSpace χ (KWMW248.Gt (D268 k Lm Gm)) f =
      A302 k Lm Gm cut χ n mu f + KWReal196.mulR χ (KWHalfB303.Brem k Lm Gm χ (remCut cut) n mu f) := by
  conv_lhs => rw [src_split cut n f]
  rw [map_add]
  rfl

/-- Pointwise defect of the split without the outer-cutoff clause: `(χ - 1) • Brem`. -/
theorem split_defect (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (χ : Point → ℝ) (n : ℕ) (mu : ℝ) (f : Source) (p : Point) :
    KWReal196.green halfSpace χ (KWMW248.Gt (D268 k Lm Gm)) f p -
        (A302 k Lm Gm cut χ n mu f p + KWHalfB303.Brem k Lm Gm χ (remCut cut) n mu f p) =
      (χ p - 1) • KWHalfB303.Brem k Lm Gm χ (remCut cut) n mu f p := by
  rw [green_eq k Lm Gm cut χ n mu f]
  show A302 k Lm Gm cut χ n mu f p + χ p • KWHalfB303.Brem k Lm Gm χ (remCut cut) n mu f p -
      (A302 k Lm Gm cut χ n mu f p + KWHalfB303.Brem k Lm Gm χ (remCut cut) n mu f p) = _
  rw [sub_smul, one_smul]
  abel

/-- Split on any patch where the outer cutoff is `1` (the clause the proof consumes). -/
theorem splitAt_of_one (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) (χ : Point → ℝ)
    (h1 : ∀ n < N, ∀ p ∈ Ω (n + 1), χ p = 1) :
    KWFinal233.SplitAt lam Ω N (KWMW248.Gt (D268 k Lm Gm)) χ (A302 k Lm Gm cut χ)
      (KWHalfB303.Brem k Lm Gm χ (remCut cut)) := by
  intro n hn mu _ _ f _ _ p hp
  have hd := split_defect k Lm Gm cut χ n mu f p
  rw [h1 n hn p hp, sub_self, zero_smul, sub_eq_zero] at hd
  exact hd

/-- PRIMARY (i): `SplitAt` at D268 with `A = A302` and `B = Brem (1 - cut)`, for every admissible `χ`,
from OCI P1 only (every `Lm`, `Gm`, `cut`, `lam`). -/
theorem splitAt_A302 (lam : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point)
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) (χ : Point → ℝ)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ) :
    KWFinal233.SplitAt lam Ω N (KWMW248.Gt (D268 k Lm Gm)) χ (A302 k Lm Gm cut χ)
      (KWHalfB303.Brem k Lm Gm χ (remCut cut)) :=
  splitAt_of_one lam Ω N k Lm Gm cut χ fun n _ _p hp => chi_one hP1 hU (n + 1) hp

/-- The `hsplit` family of `KWFinal233.final233` at D268 (A χ := A302 · cut χ, B χ := Brem · χ (1 - cut)). -/
theorem hsplit_A302 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point)
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) :
    ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.SplitAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) χ (A302 k Lm Gm cut χ)
        (KWHalfB303.Brem k Lm Gm χ (remCut cut)) :=
  fun χ hU => splitAt_A302 (-1 + nu/2) Qstar Ω N hP1 k Lm Gm cut χ hU

/-- Join: the four `ResidualsAt` pieces that involve `Gt` (SplitAt, HalfAt A, HalfAt B) with the SAME
`A302`/`cut` and `Brem`/`1 - cut`, from the accepted suppliers' named residuals
(NearGainS: 302; RemoteHS at `rho = 1 - cut`: 303; BProp268: 268/272) and the listed GLAt/RGainAt. -/
theorem residualsAt_of_named (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ)
    (R1t : StateField →ₗ[ℝ] StateField)
    (hGL : KWFinal233.GLAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) R1t)
    (hB : BProp268 k Lm Gm (-1 + nu/2) Ω N)
    (hG : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      NearGainS k Lm Gm cut χ (-1 + nu/2) Ω N)
    (hH : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWHalfB303.RemoteHS k Lm Gm (-1 + nu/2) Ω N χ (remCut cut))
    (hR : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.RGainAt (-1 + nu/2) Ω N R1t χ) :
    KWFinal233.ResidualsAt nu (KWMW248.Gt (D268 k Lm Gm)) R1t Qstar Ω N :=
  ⟨hGL, fun χ => A302 k Lm Gm cut χ, fun χ => KWHalfB303.Brem k Lm Gm χ (remCut cut), fun χ hU =>
    ⟨splitAt_A302 _ Qstar Ω N hP1 k Lm Gm cut χ hU, halfAt_A nu Qstar Ω N hP1 k Lm Gm cut χ hU (hG χ hU) hB,
      KWHalfB303.halfAtB_D268_H k Lm Gm nu Ω N χ (remCut cut) hB (hH χ hU), hR χ hU⟩⟩

/-- Consumer (HGL276.lean:44-53): `KWHGL276.CarrierResidualsSeam` with its SplitAt conjunct discharged —
it suffices to give, per admissible datum, `k Lm Gm cut` with the box/seam clauses, HalfAt of the SAME
`A302 · cut χ`, HalfAt of `Brem · χ (1 - cut)` and RGainAt. -/
theorem seam_of_halves
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∃ (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ),
          (∀ n < N, Ω n ⊆ Q0box k) ∧ SeamProp268 k Lm Gm (-1 + nu/2) Ω N ∧
          ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
            KWFinal233.HalfAt (-1 + nu/2) Ω N (A302 k Lm Gm cut χ) ∧
            KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k Lm Gm χ (remCut cut)) ∧
            KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k Lm Gm)) χ) :
    KWHGL276.CarrierResidualsSeam := by
  intro nu h0 h1 Qstar hQ Ω N hP1 hP2
  obtain ⟨k, Lm, Gm, cut, hbox, hseam, hH⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
  exact ⟨k, Lm, Gm, hbox, hseam, fun χ => A302 k Lm Gm cut χ,
    fun χ => KWHalfB303.Brem k Lm Gm χ (remCut cut), fun χ hU =>
      ⟨splitAt_A302 _ Qstar Ω N hP1 k Lm Gm cut χ hU, (hH χ hU).1, (hH χ hU).2.1, (hH χ hU).2.2⟩⟩

/-- C1 (binder identity): the near piece of the split is `KWHalfA302.A302` by definition. -/
theorem c1_binder (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (cut : ℕ → Point → ℝ) (χ : Point → ℝ) :
    A302 k Lm Gm cut χ =
      fun n _mu f => KWReal196.green halfSpace χ (KWMW248.Gt (D268 k Lm Gm)) (nearSrc cut n f) :=
  rfl

end KWSplit310
