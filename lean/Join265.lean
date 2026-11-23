import WDN265

/-!
# Job 265 join: the exists-M form (1) of `WD'`, stated exactly as one named Prop, and its consumer path

`ZeroN d D dD θ M` is statement (1) of the card on the strip: `WD' d θ w z = M z (sliceValue w z)` for every
`SliceCore w` and every strip point `z`. It is NOT proved here (outcome (ii) remainder). `MultBound` is the
081 A_O smallness of the multiplier (`|M z x|² ≤ c² |x|²/y²`). Together with H-θ they give `AOTyped d`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3WDNorm265

/-- **Statement (1)** (exists-M form, strip version), for a given multiplier `M`. -/
def ZeroN (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : KWA3StaticSlices.SpatialPoint → ℝ)
    (M : KWA3StaticSlices.SpatialPoint →
      ((Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ)) : Prop :=
  ∀ w : KWA3StaticSlices.SliceCorrection, KWA3SliceCore.SliceCore w →
    ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, WDn d θ w z = M z (KWA3SliceCore.sliceValue w z)

/-- Multiplier bound on the strip (the 081 A_O row, stated on `M`). -/
def MultBound (D : Set (ℝ × ℝ)) (dD : ℝ) (c : ℝ)
    (M : KWA3StaticSlices.SpatialPoint →
      ((Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ)) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ x : (Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ),
    ∑ r : Fin 8, ∑ k : Fin 3, (M z x r k) ^ 2 ≤
      c ^ 2 * ((∑ i : Fin 4, ∑ k : Fin 3, ((x.1 i k) ^ 2 + (x.2 i k) ^ 2)) / z 2 ^ 2)

/-- `HAOn` from (1) and the multiplier bound. -/
theorem HAOn_of_zeroN (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : KWA3StaticSlices.SpatialPoint → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc : 2 * Real.sqrt 5 * c ≤ 1)
    (M : KWA3StaticSlices.SpatialPoint →
      ((Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ))
    (hM : ZeroN d D dD θ M) (hB : MultBound D dD c M) : HAOn d D dD θ c := by
  refine ⟨hc0, hc, fun w hw z hz => ?_⟩
  rw [hM w hw z hz]
  exact hB z hz (KWA3SliceCore.sliceValue w z)

/-- Split binder through (1): per D1 disk, H-θ, (1) with some `M`, and the multiplier bound. -/
def AOSplitZ (d : KWTargetApproximation.Data) : Prop :=
  ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
    ∃ (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) (L c : ℝ)
      (M : KWA3StaticSlices.SpatialPoint →
        ((Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ)),
      KWEnergyStepC3AOTyped253.HTheta D dD θ L ∧ 0 ≤ c ∧ 2 * Real.sqrt 5 * c ≤ 1 ∧
        ZeroN d D dD θ M ∧ MultBound D dD c M

theorem AOSplitN_of_Z (d : KWTargetApproximation.Data) (h : AOSplitZ d) : AOSplitN d := by
  intro D hD
  obtain ⟨dD, θ, L, c, M, hθ, hc0, hc, hM, hB⟩ := h D hD
  exact ⟨dD, θ, L, c, hθ, HAOn_of_zeroN d D dD θ c hc0 hc M hM hB⟩

/-- **Consumer path**: `AOTyped d` (245 binder) from H-θ, (1) and the multiplier bound. -/
theorem AOTyped_of_Z (d : KWTargetApproximation.Data) (h : AOSplitZ d) :
    KWEnergyStepC3S11Lean245.AOTyped d :=
  AOTyped_of_rowsN d (AOSplitN_of_Z d h)

end KWEnergyStepC3WDNorm265

#check @KWEnergyStepC3WDNorm265.ZeroN
#check @KWEnergyStepC3WDNorm265.AOTyped_of_Z
#print axioms KWEnergyStepC3WDNorm265.HAOn_of_zeroN
#print axioms KWEnergyStepC3WDNorm265.AOSplitN_of_Z
#print axioms KWEnergyStepC3WDNorm265.AOTyped_of_Z
