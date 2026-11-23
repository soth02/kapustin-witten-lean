import MinimumTargetThreeInputs
import E3HExt146

/-!
# CORE-LOWER-BOUND-ASSEMBLY-Lean, typed repair (job core-lower-bound-typed-lean-161)

Repair of core-lower-bound-assembly-lean-150 (review R1: its reals/Prop were free, so the bundle was
kernel-equivalent to the conclusion). Here every quantity is a *defined* Lean object on the pinned
actual objects; the only binders left free are the constant `C` of the 146 bound and its proof `hB`.

* `dtSq u`    := ∫ ‖pack (ATS.timeDerivative u p)‖² d(halfSpaceMeasure)          (‖∂ₜu‖²)
* `hSq d u`   := ∫ ‖pack (ATS.transverseAt d u p)‖² d(halfSpaceMeasure)          (∫‖Hu(t)‖², HID-2)
* `cross d u` := ∫ ⟪pack (timeDerivative u p), pack (transverseAt d u p)⟫         (the N2 cross term)
* `e3Sq u`    := ∫ₜ ∫ spatialDensity (restrictCorrection u t) d(spatialMeasure)   (∫‖u(t)‖²_E3, 121 norm_sq)
* `Hact d C hB` := the 146 extension `HE3` of the actual `Hpt d` (E3 →L OutL2).

Named hypotheses (written sources in RESULT.md; never axioms):
`hN1` (R138 (a)), `hN2` (142 §§2-4, ATS:67-68 + HID-2), `hSYM` (R140 SYM), `hROOT` (115 ROOT:
ker Hact = ⊥), `h088` (088 (d) on E3), `hSLICE` (142 §5 slice-wise application integrated over t).
Nonnegativity of `dtSq`, `hSq` is *proved* here, not assumed.
The §5 algebra is the 150 template (A1), copied verbatim with provenance (Assembly150.lean:30-51).
-/

set_option autoImplicit false

noncomputable section

namespace KWCoreLowerBoundTyped161
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3EnergyCarrier KWA2CoreSobolev KWA3CoreCoerciveUniqueness
open KWA3StaticTimeSplit KWA3OutputL2 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWA3SliceEnergy KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetEnergy
open MeasureTheory

/-- Copied verbatim from KWCoreLowerBoundAssembly150.assembly_template_explicit (Assembly150.lean:30-51,
reviewed (A1) in review 150). -/
theorem assembly_template_explicit {ι : Type} (ce so dt e3 hh cr : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hso : ∀ i, 0 ≤ so i)
    (hN1 : ∀ i, ce i ^ 2 = dt i + e3 i)
    (hN2 : ∀ i, so i ^ 2 = dt i + hh i + 2 * cr i)
    (hSYM : ∀ i, cr i = 0)
    (hdt : ∀ i, 0 ≤ dt i) (hH : ∀ i, 0 ≤ hh i)
    (hb : ∀ i, e3 i ≤ c ^ 2 * hh i) :
    ∀ i, ce i ≤ max 1 c * so i := by
  intro i
  have h1 : (1:ℝ) ≤ max 1 c := le_max_left 1 c
  have h2 : c ≤ max 1 c := le_max_right 1 c
  have hC : 0 ≤ max 1 c := le_trans zero_le_one h1
  have hc2 : c ^ 2 ≤ (max 1 c) ^ 2 := pow_le_pow_left₀ hc h2 2
  have hC2 : (1:ℝ) ≤ (max 1 c) ^ 2 := by nlinarith
  have hsq : ce i ^ 2 ≤ (max 1 c * so i) ^ 2 := by
    rw [hN1 i, mul_pow, hN2 i, hSYM i]
    have := hb i
    nlinarith [hdt i, hH i, mul_le_mul_of_nonneg_right hc2 (hH i), mul_le_mul_of_nonneg_right hC2 (hdt i)]
  by_contra hlt
  push_neg at hlt
  have hpos : 0 ≤ max 1 c * so i := mul_nonneg hC (hso i)
  nlinarith [mul_self_lt_mul_self hpos hlt]

/-! ## The actual quantities (definitions, not hypotheses) -/

/-- ‖∂ₜu‖² with the ATS `timeDerivative`, on the output half-space measure. -/
def dtSq (u : Correction) : ℝ := ∫ p, ‖pack (timeDerivative u p)‖ ^ 2 ∂halfSpaceMeasure

/-- ∫‖Hu(t)‖² with the ATS `transverseAt` (HID-2: its slice is H applied to u(t)). -/
def hSq (d : Data) (u : Correction) : ℝ := ∫ p, ‖pack (transverseAt d u p)‖ ^ 2 ∂halfSpaceMeasure

/-- The N2 cross term ∫⟨∂ₜu, Hu⟩. -/
def cross (d : Data) (u : Correction) : ℝ :=
  ∫ p, @inner ℝ _ _ (pack (timeDerivative u p)) (pack (transverseAt d u p)) ∂halfSpaceMeasure

/-- ∫_ℝ ‖u(t)‖²_E3, with the 121 energy density (`coreElement_norm_sq`) of the actual time slice. -/
def e3Sq (u : Correction) : ℝ :=
  ∫ t, ∫ z, spatialDensity (restrictCorrection u t) z ∂spatialMeasure

/-- The actual H on E3: the accepted 146 extension of `Hpt d` from the named bound `hB`. -/
def Hact (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) : E3 →L[ℝ] OutL2 :=
  HE3 (T := Hpt d) (fun _ _ hv hw => Hpt_add d hv hw) (fun c v _ => Hpt_smul d c v) hB

theorem dtSq_nonneg (u : Correction) : 0 ≤ dtSq u :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem hSq_nonneg (d : Data) (u : Correction) : 0 ≤ hSq d u :=
  integral_nonneg (fun _ => sq_nonneg _)

/-! ## The typed assembly -/

/-- Explicit constant: from the typed named hypotheses and a Peetre constant `c`, `CoreLowerBound d hs.1 0 (max 1 c)`. -/
theorem core_lower_bound_typed_explicit (d : Data) (hs : ScalarData d) (c : ℝ) (hc : 0 ≤ c)
    (hN1 : ∀ u : Correction, ∀ hu : Core u, ‖coreElement 0 u hu‖ ^ 2 = dtSq u + e3Sq u)
    (hN2 : ∀ u : Correction, ∀ hu : Core u,
      ‖staticCoreOutput d hs.1 0 u hu‖ ^ 2 = dtSq u + hSq d u + 2 * cross d u)
    (hSYM : ∀ u : Correction, Core u → cross d u = 0)
    (hb : ∀ u : Correction, Core u → e3Sq u ≤ c ^ 2 * hSq d u) :
    CoreLowerBound d hs.1 0 (max 1 c) := fun u hu =>
  assembly_template_explicit (ι := Σ u : Correction, PLift (Core u))
    (fun i => ‖coreElement 0 i.1 i.2.down‖) (fun i => ‖staticCoreOutput d hs.1 0 i.1 i.2.down‖)
    (fun i => dtSq i.1) (fun i => e3Sq i.1) (fun i => hSq d i.1) (fun i => cross d i.1) c hc
    (fun _ => norm_nonneg _)
    (fun i => hN1 i.1 i.2.down) (fun i => hN2 i.1 i.2.down) (fun i => hSYM i.1 i.2.down)
    (fun i => dtSq_nonneg i.1) (fun i => hSq_nonneg d i.1) (fun i => hb i.1 i.2.down) ⟨u, ⟨hu⟩⟩

/-- **Primary.** The literal `hcoercive` premise (M3I:17-19) from hypotheses typed on the actual objects. -/
theorem hcoercive_of_typed (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hN1 : ∀ u : Correction, ∀ hu : Core u, ‖coreElement 0 u hu‖ ^ 2 = dtSq u + e3Sq u)
    (hN2 : ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∀ u : Correction, ∀ hu : Core u,
      ‖staticCoreOutput d hs.1 0 u hu‖ ^ 2 = dtSq u + hSq d u + 2 * cross d u)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖)
    (hSLICE : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C) (c : ℝ), 0 ≤ c →
      (∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖) →
      ∀ u : Correction, Core u → e3Sq u ≤ c ^ 2 * hSq d u) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∃ C0 : ℝ, 0 < C0 ∧ CoreLowerBound d hs.1 0 C0 := by
  intro hd hs
  obtain ⟨C, hB⟩ := hBound hd hs
  obtain ⟨c, hc, hP⟩ := h088 C hB (hROOT hd hs C hB)
  exact ⟨max 1 c, lt_of_lt_of_le one_pos (le_max_left 1 c),
    core_lower_bound_typed_explicit d hs c hc hN1 (hN2 hd hs) (hSYM hd hs)
      (hSLICE C hB c hc hP)⟩

/-- Consumer check: the conclusion is the `hcoercive` argument of the pinned consumer, verbatim. -/
theorem minimum_kw_target_of_typed (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hN1 : ∀ u : Correction, ∀ hu : Core u, ‖coreElement 0 u hu‖ ^ 2 = dtSq u + e3Sq u)
    (hN2 : ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∀ u : Correction, ∀ hu : Core u,
      ‖staticCoreOutput d hs.1 0 u hu‖ ^ 2 = dtSq u + hSq d u + 2 * cross d u)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖)
    (hSLICE : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C) (c : ℝ), 0 ≤ c →
      (∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖) →
      ∀ u : Correction, Core u → e3Sq u ≤ c ^ 2 * hSq d u)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWMinimumTargetThreeInputs.conditional_minimum_kw_target_three_inputs d
    (hcoercive_of_typed d hBound hN1 hN2 hSYM hROOT h088 hSLICE) hannihilator hORD

end KWCoreLowerBoundTyped161

#print axioms KWCoreLowerBoundTyped161.hcoercive_of_typed
#print axioms KWCoreLowerBoundTyped161.core_lower_bound_typed_explicit
#print axioms KWCoreLowerBoundTyped161.minimum_kw_target_of_typed
