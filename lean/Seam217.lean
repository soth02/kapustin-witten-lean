import Peetre217

/-! Job 217 seam: the 209 STATEMENT (H := Classical.choose (H_ext d C_H hB)) is the same operator as the
consumer's `Hact d C_H hB`; hence 209's literal statement follows from `peetre_E3_instance`. -/

set_option autoImplicit false

noncomputable section

namespace KWEnergyPeetreE3Lean217
open KWTargetApproximation KWRegularityImports KWA3SliceCore KWE3JetCarrier121 KWE3HExt146
open KWCoreLowerBoundTyped161 KWE3RestrictK147Rev KWEnergyRestrict170 Peetre177

/-- Both continuous extensions agree a.e. with `Hpt d v` on every core slice (171 `Hact_core_ae`,
146 `H_ext` .1), hence on the dense core (121 `coreElement_denseRange`), hence everywhere. -/
theorem Hact_eq_choose (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) :
    Hact d C hB = Classical.choose (H_ext d C hB) := by
  have hcore : ∀ p : {v : KWA3StaticSlices.SliceCorrection // SliceCore v},
      Hact d C hB (coreElement p.1 p.2) = Classical.choose (H_ext d C hB) (coreElement p.1 p.2) := by
    rintro ⟨v, hv⟩
    exact MeasureTheory.Lp.ext ((KWCoreLowerBoundBridges171.Hact_core_ae d C hB v hv).trans
      ((Classical.choose_spec (H_ext d C hB)).1 v hv).symm)
  have := coreElement_denseRange.equalizer (Hact d C hB).continuous
    (Classical.choose (H_ext d C hB)).continuous (funext hcore)
  exact ContinuousLinearMap.ext (fun X => congrFun this X)

/-- The 209 STATEMENT, literally (H := Classical.choose (H_ext d C_H hB)), compiled. -/
theorem peetre_E3_instance_209 (d : Data) (C_H : ℝ) (hB : BoundOn (Hpt d) C_H)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hRK : HRK ρ) (C : ℝ)
    (hT : ∀ v (hv : SliceCore v),
      ‖coreElement v hv‖ ≤ C * (‖Classical.choose (H_ext d C_H hB) (coreElement v hv)‖
                                 + ‖restrictKE ρ hρ (coreElement v hv)‖)) :
    let H := Classical.choose (H_ext d C_H hB)
    (IsClosed (LinearMap.ker H : Set E3) ∧ FiniteDimensional ℝ (LinearMap.ker H)) ∧
    (∃ c > 0, ∀ v ∈ (LinearMap.ker H)ᗮ, ‖v‖ ≤ c * ‖H v‖) := by
  intro H
  have e : H = Hact d C_H hB := (Hact_eq_choose d C_H hB).symm
  have hT' : CoreT d C_H hB ρ hρ C := by
    intro v hv
    rw [← e]
    exact hT v hv
  have h := peetre_E3_instance d C_H hB ρ hρ hRK C hT'
  rw [e]
  exact ⟨h.1, h.2.1⟩

end KWEnergyPeetreE3Lean217

#print axioms KWEnergyPeetreE3Lean217.Hact_eq_choose
#print axioms KWEnergyPeetreE3Lean217.peetre_E3_instance_209
