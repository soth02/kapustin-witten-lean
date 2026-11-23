import Bridges171
import Peetre177
import Main178

/-!
# Job energy-peetre-e3-lean-217: h088 of `minimum_kw_target_of_deep` (Bridges171.lean:232-233)

The R-088 E3 instance of the accepted abstract Peetre lemma (177 `peetre_abstract`) on
`Hact d C hB` (Typed161.lean:77, `= HE3 ...` of 146) and `restrictKE ρ hρ` (147 Rev, compact by
187 `primary178` under `HRK ρ`).  Named hypotheses: `hRK : HRK ρ` (IMP-RK, GT Thm 7.22) and
`hT` (086 (T) on the SliceCore dense core, 209 R3).  S10 (density extension of `hT` to all of
E3) and S11 (`max K 1`) of 209 PROOF are proved here.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyPeetreE3Lean217
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports KWA1Operator
open KWA3SliceCore KWE3JetCarrier121 KWE3HExt146 KWCoreLowerBoundTyped161
open KWE3RestrictK147Rev KWEnergyRestrict170 KWEnergyCutoff178 Peetre177

/-- The (T) estimate on the dense core for the actual `Hact d C hB` (209 `hT`, with `H := Hact`). -/
def CoreT (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : ℝ) : Prop :=
  ∀ v (hv : SliceCore v),
    ‖coreElement v hv‖ ≤ K * (‖Hact d C hB (coreElement v hv)‖ + ‖restrictKE ρ hρ (coreElement v hv)‖)

/-- S10: density extension of (T) from the SliceCore image to all of E3 (121 `coreElement_denseRange`). -/
theorem S10_extend (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : ℝ)
    (hT : CoreT d C hB ρ hρ K) :
    ∀ X : E3, ‖X‖ ≤ K * (‖Hact d C hB X‖ + ‖restrictKE ρ hρ X‖) := by
  intro X
  refine coreElement_denseRange.induction_on (p := fun X : E3 =>
      ‖X‖ ≤ K * (‖Hact d C hB X‖ + ‖restrictKE ρ hρ X‖)) X ?_ ?_
  · exact isClosed_le continuous_norm
      (continuous_const.mul (((Hact d C hB).continuous.norm).add (restrictKE ρ hρ).continuous.norm))
  · rintro ⟨v, hv⟩
    exact hT v hv

/-- S11: the Peetre estimate with a positive constant `max K 1`. -/
theorem S11_peetre (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : ℝ)
    (hT : CoreT d C hB ρ hρ K) : PeetreEst (Hact d C hB) (restrictKE ρ hρ) (max K 1) := by
  intro X
  have h := S10_extend d C hB ρ hρ K hT X
  have hs : 0 ≤ ‖Hact d C hB X‖ + ‖restrictKE ρ hρ X‖ := by positivity
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) hs)

/-- The 209 (a)-(b) instance (all four 177 clauses), on the consumer's `Hact`. -/
theorem peetre_E3_instance (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hRK : HRK ρ) (K : ℝ) (hT : CoreT d C hB ρ hρ K) :
    (IsClosed (LinearMap.ker (Hact d C hB) : Set E3) ∧ FiniteDimensional ℝ (LinearMap.ker (Hact d C hB))) ∧
    (∃ c > 0, ∀ v ∈ (LinearMap.ker (Hact d C hB))ᗮ, ‖v‖ ≤ c * ‖Hact d C hB v‖) ∧
    IsClosed (Set.range (Hact d C hB)) ∧
    (LinearMap.ker (Hact d C hB) = ⊥ → ∃ c > 0, ∀ v : E3, ‖v‖ ≤ c * ‖Hact d C hB v‖) :=
  peetre_abstract (Hact d C hB) (restrictKE ρ hρ) (primary178 ρ hρ hRK) (max K 1)
    (lt_of_lt_of_le one_pos (le_max_right K 1)) (S11_peetre d C hB ρ hρ K hT)

/-- **Primary.** The literal h088 premise type of `minimum_kw_target_of_deep` (Bridges171.lean:232-233),
from `hRK` and the core (T) estimate for every `(C, hB)`. -/
theorem h088_of_hRK_hT (d : Data) (ρ : ℝ) (hρ : 0 ≤ ρ) (hRK : HRK ρ)
    (hT : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), ∃ K : ℝ, CoreT d C hB ρ hρ K) :
    ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖ := by
  intro C hB hker
  obtain ⟨K, hK⟩ := hT C hB
  obtain ⟨c, hc, hb⟩ := (peetre_E3_instance d C hB ρ hρ hRK K hK).2.2.2 hker
  exact ⟨c, hc.le, hb⟩

/-- Consumer check: `minimum_kw_target_of_deep` with h088 replaced by `hRK` and `hT`. -/
theorem minimum_kw_target_of_deep_hRK_hT (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, KWA2CoreSobolev.Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hRK : HRK ρ)
    (hT : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), ∃ K : ℝ, CoreT d C hB ρ hρ K)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWCoreLowerBoundBridges171.minimum_kw_target_of_deep d hBound hSYM hROOT
    (h088_of_hRK_hT d ρ hρ hRK hT) hannihilator hORD

end KWEnergyPeetreE3Lean217

#print axioms KWEnergyPeetreE3Lean217.S10_extend
#print axioms KWEnergyPeetreE3Lean217.S11_peetre
#print axioms KWEnergyPeetreE3Lean217.peetre_E3_instance
#print axioms KWEnergyPeetreE3Lean217.h088_of_hRK_hT
#print axioms KWEnergyPeetreE3Lean217.minimum_kw_target_of_deep_hRK_hT
