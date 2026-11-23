import A3OrdinaryIteration

/-!
# Job 214: ORDINARY-CALCULUS-GAIN-SUM-Lean

(L1) `WeightedHolderOn` is closed under `+` with constant `C_A + C_B` (`scaled_sum`, `weightedHolder_sum`);
(L2) it transfers along `EqOn` on the patch (`weightedHolder_eqOn`);
(L3) the gain clause of `KWA3OrdinaryIteration.FixedOrdinaryCalculus` (A3OrdinaryIteration.lean:25-27)
follows from named hypotheses `hsplit`, `hnear`, `hrem` (`gain_sum`).  The near / remote estimates
(reviews 198/199, accepted written) stay named hypotheses; nothing is assumed as an axiom.
-/

noncomputable section
namespace KWGain214
open KWTargetPerturbation Set

section Typed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- L1, constant form: the explicit `C_A + C_B` on both clauses (review 204 S6). -/
theorem scaled_sum {Ω : Set Point} {a gamma CA CB : ℝ} {A B : Point → E}
    (hA : KWA3HolderSpace.ScaledHolderBound Ω gamma CA (KWA3HolderSpace.normalizedField a A))
    (hB : KWA3HolderSpace.ScaledHolderBound Ω gamma CB (KWA3HolderSpace.normalizedField a B)) :
    KWA3HolderSpace.ScaledHolderBound Ω gamma (CA + CB) (KWA3HolderSpace.normalizedField a (A + B)) := by
  have heq : KWA3HolderSpace.normalizedField a (A + B) =
      fun p => KWA3HolderSpace.normalizedField a A p + KWA3HolderSpace.normalizedField a B p := by
    funext p
    simp only [KWA3HolderSpace.normalizedField, Pi.add_apply, smul_add]
  rw [heq]
  constructor
  · intro p hp
    exact (norm_add_le _ _).trans (add_le_add (hA.1 p hp) (hB.1 p hp))
  · intro p hp q hq hpq
    calc
      ‖(KWA3HolderSpace.normalizedField a A p + KWA3HolderSpace.normalizedField a B p) -
          (KWA3HolderSpace.normalizedField a A q + KWA3HolderSpace.normalizedField a B q)‖
          = ‖(KWA3HolderSpace.normalizedField a A p - KWA3HolderSpace.normalizedField a A q) +
            (KWA3HolderSpace.normalizedField a B p - KWA3HolderSpace.normalizedField a B q)‖ := by
            congr 1; abel
      _ ≤ ‖KWA3HolderSpace.normalizedField a A p - KWA3HolderSpace.normalizedField a A q‖ +
            ‖KWA3HolderSpace.normalizedField a B p - KWA3HolderSpace.normalizedField a B q‖ :=
            norm_add_le _ _
      _ ≤ CA * (dist p q / p 3) ^ gamma + CB * (dist p q / p 3) ^ gamma :=
            add_le_add (hA.2 p hp q hq hpq) (hB.2 p hp q hq hpq)
      _ = (CA + CB) * (dist p q / p 3) ^ gamma := by ring

/-- L1: closure of `WeightedHolderOn Ω a γ` under `+`. -/
theorem weightedHolder_sum {Ω : Set Point} {a gamma : ℝ} {A B : Point → E}
    (hA : KWA3HolderSpace.WeightedHolderOn Ω a gamma A)
    (hB : KWA3HolderSpace.WeightedHolderOn Ω a gamma B) :
    KWA3HolderSpace.WeightedHolderOn Ω a gamma (A + B) := by
  obtain ⟨CA, hCA, hA⟩ := hA
  obtain ⟨CB, hCB, hB⟩ := hB
  exact ⟨CA + CB, add_nonneg hCA hCB, scaled_sum hA hB⟩

/-- L2: `EqOn` transfer on the patch. -/
theorem weightedHolder_eqOn {Ω : Set Point} {a gamma : ℝ} {F G : Point → E}
    (hFG : EqOn F G Ω) (hG : KWA3HolderSpace.WeightedHolderOn Ω a gamma G) :
    KWA3HolderSpace.WeightedHolderOn Ω a gamma F := by
  obtain ⟨C, hC, hval, hdiff⟩ := hG
  refine ⟨C, hC, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · simpa only [KWA3HolderSpace.normalizedField, hFG hp] using hval p hp
  · simpa only [KWA3HolderSpace.normalizedField, hFG hp, hFG hq] using hdiff p hp q hq hpq

/-- L3, typed layer: abstract value carriers `V` (sources) and `E` (states). -/
theorem gain_sum_typed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (green : (Point → V) →ₗ[ℝ] (Point → E)) (patch : ℕ → Set Point) (N : ℕ) (lam gamma : ℝ)
    (A B : ℕ → ℝ → (Point → V) → (Point → E))
    (hsplit : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Point → V,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        EqOn (green f) (A n mu f + B n mu f) (patch (n + 1)))
    (hnear : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Point → V,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (A n mu f))
    (hrem : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Point → V,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (B n mu f)) :
    ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Point → V,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (green f) := by
  intro n hn mu h1 h2 f hs hw
  exact weightedHolder_eqOn (hsplit n hn mu h1 h2 f hs hw)
    (weightedHolder_sum (hnear n hn mu h1 h2 f hs hw) (hrem n hn mu h1 h2 f hs hw))

end Typed

/-- L3 at the KW carriers: exactly the `gain` field type of `FixedOrdinaryCalculus`
(A3OrdinaryIteration.lean:25-27) for this `green`. -/
theorem gain_sum (green : KWA3OrdinaryParametrix.Source →ₗ[ℝ] KWA3OrdinaryParametrix.StateField)
    (patch : ℕ → Set Point) (N : ℕ) (lam gamma : ℝ)
    (A B : ℕ → ℝ → KWA3OrdinaryParametrix.Source → KWA3OrdinaryParametrix.StateField)
    (hsplit : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : KWA3OrdinaryParametrix.Source,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        EqOn (green f) (A n mu f + B n mu f) (patch (n + 1)))
    (hnear : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : KWA3OrdinaryParametrix.Source,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (A n mu f))
    (hrem : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : KWA3OrdinaryParametrix.Source,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (B n mu f)) :
    ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : KWA3OrdinaryParametrix.Source,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (green f) :=
  gain_sum_typed green patch N lam gamma A B hsplit hnear hrem

/-- Consumer-shape check: with the other eight fields supplied, `gain_sum` fills the
`gain` field of the pinned structure verbatim. -/
noncomputable def focOfSplit (R : Correction) (lam gamma : ℝ) (patch : ℕ → Set Point) (N : ℕ)
    (green : KWA3OrdinaryParametrix.Source →ₗ[ℝ] KWA3OrdinaryParametrix.StateField)
    (remainder : KWA3OrdinaryParametrix.StateField →ₗ[ℝ] KWA3OrdinaryParametrix.StateField)
    (hg0 : 0 < gamma) (hg1 : gamma ≤ 1) (hh : ∀ n ≤ N, KWA3HolderSpace.HeightPatch (patch n))
    (hnest : ∀ n < N, patch (n + 1) ⊆ patch n)
    (hresp : ∀ f g : KWA3OrdinaryParametrix.Source, EqOn f g halfSpace →
      EqOn (green f) (green g) halfSpace)
    (hleft : ∀ n < N, ∀ w : Correction, KWA3OrdinaryParametrix.OrdinaryDomainData (patch n) lam w →
      EqOn (green (KWA1Operator.physicalLinear R w))
        (fun p => correctionValue w p - remainder (correctionValue w) p) halfSpace)
    (A B : ℕ → ℝ → KWA3OrdinaryParametrix.Source → KWA3OrdinaryParametrix.StateField)
    (hsplit : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : KWA3OrdinaryParametrix.Source,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        EqOn (green f) (A n mu f + B n mu f) (patch (n + 1)))
    (hnear : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : KWA3OrdinaryParametrix.Source,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (A n mu f))
    (hrem : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : KWA3OrdinaryParametrix.Source,
      KWA3OrdinaryParametrix.SupportedInHalfSpace (patch n) f →
      KWA3HolderSpace.WeightedHolderOn (patch n) (mu - 1) gamma f →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (B n mu f))
    (hrgain : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ w : Correction,
      KWA3OrdinaryParametrix.OrdinaryDomainData (patch n) lam w →
        KWA3HolderSpace.WeightedHolderOn (patch (n + 1)) mu gamma (remainder (correctionValue w))) :
    KWA3OrdinaryIteration.FixedOrdinaryCalculus R lam gamma patch N where
  green := green
  remainder := remainder
  gamma_pos := hg0
  gamma_le_one := hg1
  height := hh
  nested := hnest
  respects_halfSpace := hresp
  left_identity := hleft
  gain := gain_sum green patch N lam gamma A B hsplit hnear hrem
  remainder_gain := hrgain

end KWGain214
