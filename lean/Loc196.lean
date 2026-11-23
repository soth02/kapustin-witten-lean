import Real196

/-! Discharge of the locality bridge `hLoc` of `KWReal196.real196` for the actual
`KWA1Operator.physicalLinear` (A1Operator.lean:16): if the correction vanishes near `p`,
all eight rows vanish at `p`, for every background `R`. -/
noncomputable section
open Set Filter Topology

namespace KWReal196
open KWTargetPerturbation

theorem coordDeriv_of_eventually_zero (f : KWStaticKWDerivatives.Point → ℝ)
    (p : KWStaticKWDerivatives.Point) (h : ∀ᶠ q in 𝓝 p, f q = 0) (axis : Fin 4) :
    KWStaticKWDerivatives.coordDeriv f p axis = 0 := by
  unfold KWStaticKWDerivatives.coordDeriv
  have hc : Continuous (fun s : ℝ => Function.update p axis s) := by
    exact continuous_const.update axis continuous_id
  have hc' : Tendsto (fun s : ℝ => Function.update p axis s) (𝓝 (p axis)) (𝓝 p) := by
    have := hc.tendsto (p axis)
    simpa [Function.update_eq_self] using this
  have hev : KWStaticKWDerivatives.slice f p axis =ᶠ[𝓝 (p axis)] fun _ => (0 : ℝ) :=
    hc'.eventually h
  rw [hev.deriv_eq]
  simp

theorem physicalLinear_local (R w : Correction) (p : Point)
    (h : ∀ᶠ q in 𝓝 p, correctionValue w q = 0) : KWA1Operator.physicalLinear R w p = 0 := by
  have h1 : ∀ᶠ q in 𝓝 p, w.1 q = 0 := h.mono fun q hq => by
    simpa [correctionValue] using congrArg Prod.fst hq
  have h2 : ∀ᶠ q in 𝓝 p, w.2 q = 0 := h.mono fun q hq => by
    simpa [correctionValue] using congrArg Prod.snd hq
  have a0 : w.1 p = 0 := h1.self_of_nhds
  have b0 : w.2 p = 0 := h2.self_of_nhds
  have da0 : KWStaticKWReconstruction.derivatives w.1 p = 0 := by
    funext axis i k
    exact coordDeriv_of_eventually_zero _ p (h1.mono fun q hq => by simp [hq]) axis
  have db0 : KWStaticKWReconstruction.derivatives w.2 p = 0 := by
    funext axis i k
    exact coordDeriv_of_eventually_zero _ p (h2.mono fun q hq => by simp [hq]) axis
  unfold KWA1Operator.physicalLinear
  simp only [a0, b0, da0, db0]
  funext r
  fin_cases r <;>
    simp [KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
      KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.bracket, KWStaticKWAlgebra.hodge]

/-- `real196` with the locality bridge discharged: remaining named hypotheses are the patch
geometry (`hpatch`, `hopen`) and the written-supplier identity `hGL`. -/
theorem real196_loc (Qstar U : Set (Fin 3 → ℝ)) (hQ : IsCompact Qstar) (hUo : IsOpen U) (hQU : Qstar ⊆ U)
    (R : Correction) (lam : ℝ) (patch : ℕ → Set Point) (N : ℕ)
    (hpatch : ∀ n < N, ∀ p ∈ patch n,
      KWTargetApproximation.boundaryPoint p ∈ Qstar ∧ p 3 ∈ Icc (0 : ℝ) 1)
    (hopen : ∀ n < N, IsOpen (halfSpace \ patch n))
    (Gt : KWA3OrdinaryParametrix.Source →ₗ[ℝ] KWA3OrdinaryParametrix.StateField)
    (R1t : KWA3OrdinaryParametrix.StateField →ₗ[ℝ] KWA3OrdinaryParametrix.StateField)
    (hGL : ∀ n < N, ∀ w : Correction, KWA3OrdinaryParametrix.OrdinaryDomainData (patch n) lam w →
      EqOn (Gt (cutR halfSpace (fun _ => (1 : ℝ)) (KWA1Operator.physicalLinear R w)))
        (fun p => correctionValue w p - R1t (cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) p)
        halfSpace) :
    ∃ χ : Point → ℝ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout U) χ ∧
      (∀ f g : KWA3OrdinaryParametrix.Source, EqOn f g halfSpace →
        EqOn (green halfSpace χ Gt f) (green halfSpace χ Gt g) halfSpace) ∧
      (∀ n < N, ∀ w : Correction, KWA3OrdinaryParametrix.OrdinaryDomainData (patch n) lam w →
        EqOn (green halfSpace χ Gt (KWA1Operator.physicalLinear R w))
          (fun p => correctionValue w p - remainder halfSpace χ R1t (correctionValue w) p) halfSpace) :=
  real196 Qstar U hQ hUo hQU R lam patch N hpatch hopen (physicalLinear_local R) Gt R1t hGL

end KWReal196
