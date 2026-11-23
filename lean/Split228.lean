import Peetre217
import Seam217
import Sym218

/-!
# Job energy-core-t-lean-228 (ENERGY-CORE-T-Lean): outcome (ii) SPLIT of `hT`

`hT : ∀ C hB, ∃ K, CoreT d C hB ρ hρ K` (Peetre217.lean:25-27, :61) split into the steps of the written
(T) (085 C3 estimate + 086 (d) density).  The first missing step is `StepC3` (085 (T) on C3); no accepted
Lean declaration concludes it (first test, controls/first-test.md).  Everything else is compiled here:
the Hact/Hpt identification on the core (from 146 `H_ext` and 217 `Hact_eq_choose`), the assembly
`StepC3 → hT` at `ρ := R`, and the combined noSYM (218) + hRK/hT (217) re-export of
`KWCoreLowerBoundBridges171.minimum_kw_target_of_deep` (Bridges171.lean:224-240).
`StepC3` is a named hypothesis (deep written input, accepted 085 in writing only), never an axiom.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyCoreTLean228

/-- **Step S4 (MISSING in Lean; written: accepted 085 (T) on C3, 085P:105-107, 086:141).**
For every SliceCore field `v`, with `Hpt d v ∈ L²`, the E3 norm is bounded by the L² norm of `Hpt d v`
plus the L² norm of the restriction to `KsetE R`, with one constant `K` independent of `C`, `hB`. -/
def StepC3 (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∃ K : ℝ, ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
    ‖KWE3JetCarrier121.coreElement v hv‖ ≤
      K * (‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
        ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖)

/-- **Step S1 (proved here).** On the core, `Hact` is the L² class of the pointwise `Hpt d v`
(146 `H_ext` row 1 through 217 `Hact_eq_choose`). -/
theorem stepHact (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure) :
    KWCoreLowerBoundTyped161.Hact d C hB (KWE3JetCarrier121.coreElement v hv) =
      hm.toLp (KWE3HExt146.Hpt d v) := by
  rw [KWEnergyPeetreE3Lean217.Hact_eq_choose]
  apply MeasureTheory.Lp.ext
  exact ((Classical.choose_spec (KWE3HExt146.H_ext d C hB)).1 v hv).trans hm.coeFn_toLp.symm

/-- **Step S5 (assembly, proved here).** `StepC3 d R hR` gives the literal `hT` of
`h088_of_hRK_hT` (Peetre217.lean:61) at `ρ := R`, for every `(C, hB)` with the same `K`. -/
theorem hT_of_C3 (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) (hC3 : StepC3 d R hR) :
    ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      ∃ K : ℝ, KWEnergyPeetreE3Lean217.CoreT d C hB R hR K := by
  intro C hB
  obtain ⟨K, hK⟩ := hC3
  refine ⟨K, fun v hv => ?_⟩
  obtain ⟨hm, -⟩ := hB.2 v hv
  rw [stepHact d C hB v hv hm]
  exact hK v hv hm

/-- h088 (Bridges171.lean:232-233) from `HRK R` (literature IMP-RK) and `StepC3` (085, written). -/
theorem h088_of_hRK_C3 (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R)
    (hRK : KWEnergyRestrict170.HRK R) (hC3 : StepC3 d R hR) :
    ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : KWE3JetCarrier121.E3, ‖X‖ ≤ c * ‖KWCoreLowerBoundTyped161.Hact d C hB X‖ :=
  KWEnergyPeetreE3Lean217.h088_of_hRK_hT d R hR hRK (hT_of_C3 d R hR hC3)

/-- **P5 combined re-export (card form).** `minimum_kw_target_of_deep` minus hSYM (218 `hSYM_actual`)
and minus h088 (replaced by `ρ, hρ, hRK, hT`). -/
theorem minimum_kw_target_noSYM_hRK_hT (d : KWTargetApproximation.Data)
    (hBound : ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∃ C : ℝ, KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (hROOT : ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hRK : KWEnergyRestrict170.HRK ρ)
    (hT : ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      ∃ K : ℝ, KWEnergyPeetreE3Lean217.CoreT d C hB ρ hρ K)
    (hannihilator : ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : KWMinimumTarget.MinimumKWTarget d :=
  KWCoreSymHC3Lean218.minimum_kw_target_of_deep_noSYM d hBound hROOT
    (KWEnergyPeetreE3Lean217.h088_of_hRK_hT d ρ hρ hRK hT) hannihilator hORD

/-- The same re-export with `hT` replaced by the single missing step `StepC3` at `ρ := R`. -/
theorem minimum_kw_target_noSYM_hRK_C3 (d : KWTargetApproximation.Data)
    (hBound : ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∃ C : ℝ, KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (hROOT : ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥)
    (R : ℝ) (hR : 0 ≤ R) (hRK : KWEnergyRestrict170.HRK R) (hC3 : StepC3 d R hR)
    (hannihilator : ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : KWMinimumTarget.MinimumKWTarget d :=
  minimum_kw_target_noSYM_hRK_hT d hBound hROOT R hR hRK (hT_of_C3 d R hR hC3) hannihilator hORD

/-! ## Compiled step list (outcome (ii)); status strings are data, checked against the declarations below -/

/-- One row per (T) step: id, Lean Prop / declaration, status. -/
def stepList : List (String × String × String) :=
  [("S0", "KWE3JetCarrier121.coreElement_norm_sq (E3 norm = ∫ spatialDensity)", "accepted Lean declaration (121)"),
   ("S1", "KWEnergyCoreTLean228.stepHact (Hact on core = toLp (Hpt d v))", "proved here from 146 H_ext + 217 Hact_eq_choose"),
   ("S2", "KWE3RestrictK147Rev.restrictKE R hR (L2(KsetE R) term)", "accepted Lean declaration (147 Rev, used by 217)"),
   ("S3", "Hpt d = 080 (0.1) H (coefficient identity)", "written only (209 R6, 109 C2/146), not a Lean Prop here"),
   ("S4", "KWEnergyCoreTLean228.StepC3 (085 (T) on C3)", "MISSING (first missing step)"),
   ("S5", "KWEnergyCoreTLean228.hT_of_C3 (StepC3 -> hT at rho := R)", "proved here"),
   ("S6", "KWEnergyPeetreE3Lean217.S10_extend (086 (d) density C3 -> E3)", "accepted Lean declaration (Peetre217.lean:30)"),
   ("S7", "rho-monotonicity of restrictKE", "not needed: consumer instantiated at rho := R")]

-- Every declaration named in stepList resolves in the environment (line-per-row receipt).
open Lean Elab Command in
run_cmd do
  for n in [``KWE3JetCarrier121.coreElement_norm_sq, ``KWEnergyCoreTLean228.stepHact,
      ``KWE3RestrictK147Rev.restrictKE, ``KWEnergyCoreTLean228.StepC3, ``KWEnergyCoreTLean228.hT_of_C3,
      ``KWEnergyPeetreE3Lean217.S10_extend, ``KWEnergyPeetreE3Lean217.CoreT] do
    let env ← getEnv
    let mod := match env.getModuleIdxFor? n with
      | some i => toString (env.header.moduleNames[i.toNat]!)
      | none => "this-module"
    logInfo m!"STEPDECL name={n} resolved={env.contains n} module={mod}"

end KWEnergyCoreTLean228

#print axioms KWEnergyCoreTLean228.stepHact
#print axioms KWEnergyCoreTLean228.hT_of_C3
#print axioms KWEnergyCoreTLean228.h088_of_hRK_C3
#print axioms KWEnergyCoreTLean228.minimum_kw_target_noSYM_hRK_hT
#print axioms KWEnergyCoreTLean228.minimum_kw_target_noSYM_hRK_C3
