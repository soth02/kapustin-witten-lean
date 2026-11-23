import RGain238

/-! Job 238 controls. C1 non-vacuity (R1t := 0), C2 same-weight mutant (typed one-dimensional model,
compiled negation), chi0 independence (L-3dddf7be0846). C3 binder identity and C4 stamps: Census238. -/
noncomputable section
open Set

namespace KWRGain238Controls
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- C1: `R1t := 0` satisfies the named Prop. -/
theorem c1_zero (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) : KWRGain238.RGainOp lam Ω N 0 := by
  intro n _ mu _ _ w _
  refine ⟨0, le_rfl, fun p _ => ?_, fun p _ q _ _ => ?_⟩ <;>
    simp [KWA3HolderSpace.normalizedField]

/-- C1: the re-export elaborates with `R1t := 0` and the C1 witness in the `hop` slot. -/
theorem c1_live (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (Gt : Source →ₗ[ℝ] StateField) (hGL : KWFinal233.GLAt (-1 + nu/2) Ω N Gt 0)
    (A B : ℕ → ℝ → Source → StateField)
    (hsplit : KWFinal233.SplitAt (-1 + nu/2) Ω N Gt (KWRGain238.chi0 Qstar hQ) A B)
    (hnear : KWFinal233.HalfAt (-1 + nu/2) Ω N A) (hrem : KWFinal233.HalfAt (-1 + nu/2) Ω N B) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  KWRGain238.final238_chi0 nu Qstar hQ Ω N hP1 hP2 Gt 0 hGL A B hsplit hnear hrem (c1_zero _ _ _)

/-- C1 (primary at chi0): `RGainAt` at `chi0` for `R1t := 0` via the new lemma. -/
theorem c1_rgain_chi0 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) :
    KWFinal233.RGainAt (-1 + nu/2) Ω N 0 (KWRGain238.chi0 Qstar hQ) :=
  KWRGain238.rgainAt_chi0 nu Qstar hQ Ω N hP1 0 (c1_zero _ _ _)

/-- One-dimensional height model of the norm clause of `KWA3HolderSpace.WeightedHolderOn`
(`normalizedField a f p = (p 3)^(-a) • f p`, height `z ∈ (0,1]`). -/
noncomputable def HolW (a : ℝ) (f : ℝ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ioc (0:ℝ) 1, ‖z ^ (-a) • f z‖ ≤ C

/-- C2 (seam-level, compiled negation): the same-weight mutant of `RGainOp` (weight `lam` in, weight
`lam` out, no gain) does NOT yield the gain conclusion at `lam = -1 < mu = 0 < 1`: `R := id` satisfies
the mutant, and `f z = z⁻¹` has `z^1 · f z = 1` bounded but `z^0 · f z = z⁻¹` unbounded on `(0,1]`. -/
theorem c2_same_weight_mutant :
    ¬ (∀ R : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ), (∀ f, HolW (-1) f → HolW (-1) (R f)) →
        ∀ f, HolW (-1) f → HolW 0 (R f)) := by
  intro h
  have hf : HolW (-1) (fun z => z⁻¹) := ⟨1, zero_le_one, fun z hz => by
    have hz0 : z ≠ 0 := hz.1.ne'
    simp [Real.rpow_one, hz0]⟩
  obtain ⟨C, hC, hb⟩ := h LinearMap.id (fun f hf => hf) _ hf
  have hpos : (0:ℝ) < C + 1 := by linarith
  have hz : 1 / (C + 1) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hpos]; linarith⟩
  have := hb _ hz
  simp [abs_of_pos hpos] at this
  linarith

/-- chi0 is taken from an existential: `RGainAt` does not depend on which admissible cutoff is chosen. -/
theorem chi0_indep (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (R1t : StateField →ₗ[ℝ] StateField) (χ : Point → ℝ)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ) :
    KWFinal233.RGainAt (-1 + nu/2) Ω N R1t (KWRGain238.chi0 Qstar hQ) ↔
      KWFinal233.RGainAt (-1 + nu/2) Ω N R1t χ :=
  ⟨KWReview233.rgain_indep _ N hP1 hP2 R1t (KWRGain238.chi0_U Qstar hQ) hU,
   KWReview233.rgain_indep _ N hP1 hP2 R1t hU (KWRGain238.chi0_U Qstar hQ)⟩

/-- Converse probe (adopted C3 rule): on the patch data (P1) and an admissible cutoff, `RGainAt` implies
`RGainOp`. Together with `KWRGain238.rgainAt_of_op` the named Prop is EQUIVALENT to `hrgain` at `chi0`:
the reduction is exact but algebra-only (it only removes the cutoff, which is `1` on the patches). -/
theorem converse_op_of_rgainAt (lam : ℝ) {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) {V : Set Point} (R1t : StateField →ₗ[ℝ] StateField)
    {χ : Point → ℝ} (hU : KWUry188.UClauses (KWUry188.Kin Qstar) V χ)
    (h : KWFinal233.RGainAt lam Ω N R1t χ) : KWRGain238.RGainOp lam Ω N R1t := by
  intro n hn mu h1 h2 w hw
  refine KWReview233.holder_congr (h n hn mu h1 h2 w hw) (fun p hp => ?_)
  have hs := hw.2.1
  simp only [KWReal196.remainder, KWReal196.mulR, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    KWReview233.cut_indep hP1 hU n _ hs, KWReview233.chi_one hP1 hU (n + 1) p hp, one_smul]

theorem op_iff_rgain_chi0 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (R1t : StateField →ₗ[ℝ] StateField) :
    KWRGain238.RGainOp (-1 + nu/2) Ω N R1t ↔
      KWFinal233.RGainAt (-1 + nu/2) Ω N R1t (KWRGain238.chi0 Qstar hQ) :=
  ⟨KWRGain238.rgainAt_chi0 nu Qstar hQ Ω N hP1 R1t,
   converse_op_of_rgainAt _ N hP1 R1t (KWRGain238.chi0_U Qstar hQ)⟩

end KWRGain238Controls

#print axioms KWRGain238Controls.c1_zero
#print axioms KWRGain238Controls.c1_live
#print axioms KWRGain238Controls.c1_rgain_chi0
#print axioms KWRGain238Controls.c2_same_weight_mutant
#print axioms KWRGain238Controls.chi0_indep
#print axioms KWRGain238Controls.converse_op_of_rgainAt
#print axioms KWRGain238Controls.op_iff_rgain_chi0
