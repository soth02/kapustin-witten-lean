import Typed161
import A3NormIntegrals
import A3SliceEnergy
import A3SliceCore

/-!
# CORE-LOWER-BOUND-ASSEMBLY-Lean, bridges discharged (job core-lower-bound-bridges-lean-171)

Repair of core-lower-bound-typed-lean-161 (review 161 D2 / obligation 1). The three Lean bridges of
`KWCoreLowerBoundTyped161.hcoercive_of_typed` are proved here on the actual objects:

* `hN1_actual`   copied verbatim from `KWReview161Probe.hN1_actual` (review src/ReviewProbe161.lean:11-18);
* `hN2_actual`   from `static_norm_sq` (A3NormIntegrals:78), `actual_static_time_split` (ATS:67),
                 `normalize_pack_norm` (ATS:54), `pack_add` (146:104), `norm_add_sq_real`;
* `hSLICE_actual` from `restrict_core` (A3SliceCore:49), `coreElement_norm_sq` (121:170),
                 the 146 extension identity on the core (146:292-297, re-derived), `transverseAt_restrict`
                 (A3StaticSlices:125), `integral_slices` (A3SliceMeasure:60).

The primary theorem re-exports the literal `hcoercive` premise (M3I:17-19) from the four deep inputs
`hBound hSYM hROOT h088` only, typed exactly as in Typed161.lean:105-117.
-/

set_option autoImplicit false

noncomputable section

namespace KWCoreLowerBoundBridges171
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3EnergyCarrier KWA2CoreSobolev KWA3CoreCoerciveUniqueness
open KWA3StaticTimeSplit KWA3OutputL2 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWA3SliceEnergy KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetEnergy
open KWA3NormIntegrals KWA3CoreIBP KWCoreLowerBoundTyped161
open KWA1Operator
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Filter

/-! ## hN1 (copied from the review 161 probe, with provenance) -/

/-- Copied verbatim from `KWReview161Probe.hN1_actual` (review 161 src/ReviewProbe161.lean:11-18). -/
theorem hN1_actual : ∀ u : Correction, ∀ hu : Core u,
    ‖KWA3EnergyCarrier.coreElement 0 u hu‖ ^ 2 = dtSq u + e3Sq u := by
  intro u hu
  rw [KWA3NormIntegrals.core_norm_sq u hu, integrated_energy_split u hu]
  congr 1
  unfold dtSq
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by simp only [timeDensity, pack_norm_sq])

/-! ## Integrability of the actual pieces -/

theorem timeDerivative_continuous (u : Correction) (hu : Core u) :
    Continuous (fun p => timeDerivative u p) := by
  have hc : ∀ a : Slot, Continuous (fun p => coordDeriv (fun q => coefficient u q a) p 0) :=
    fun a => (D_smooth _ (coefficient_core u hu a).1 0).continuous
  have h1 : ∀ (i : Fin 4) (k : Fin 3),
      Continuous (fun p => coordDeriv (fun q => u.1 q i k) p 0) := fun i k => by
    simpa [coefficient] using hc (0, i, k)
  have h2 : ∀ (i : Fin 4) (k : Fin 3),
      Continuous (fun p => coordDeriv (fun q => u.2 q i k) p 0) := fun i k => by
    simpa [coefficient] using hc (1, i, k)
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  fin_cases r <;>
    simp only [timeDerivative, KWStaticKWReconstruction.derivatives] <;>
    first
    | exact h1 _ _
    | exact h2 _ _
    | simpa using h1 _ _
    | simpa using h2 _ _

theorem timeDerivative_memLp (u : Correction) (hu : Core u) :
    MemLp (fun p => pack (timeDerivative u p)) 2 halfSpaceMeasure := by
  have hm : AEStronglyMeasurable (fun p => pack (timeDerivative u p)) halfSpaceMeasure :=
    (packMap.continuous.comp (timeDerivative_continuous u hu)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  simpa only [timeDensity, pack_norm_sq] using timeDensity_integrable u hu

theorem transverse_pack_eq (d : Data) (u : Correction) (p : Point) :
    pack (transverseAt d u p) = normalizedMap (pack (staticLinear d u p)) - pack (timeDerivative u p) := by
  rw [normalizedMap_pack, actual_static_time_split, pack_add]
  abel

theorem transverse_memLp (d : Data) (hs : ScalarSmooth d) (u : Correction) (hu : Core u) :
    MemLp (fun p => pack (transverseAt d u p)) 2 halfSpaceMeasure := by
  have hF : MemLp (fun p => pack (staticLinear d u p)) 2 halfSpaceMeasure := by
    simpa only [weightedOutput_zero] using static_output_memLp d hs 0 u hu
  have heq : (fun p => pack (transverseAt d u p)) =
      fun p => normalizedMap (pack (staticLinear d u p)) - pack (timeDerivative u p) :=
    funext (transverse_pack_eq d u)
  rw [heq]
  exact (normalizedMap.comp_memLp' hF).sub (timeDerivative_memLp u hu)

theorem transverse_sq_integrable (d : Data) (hs : ScalarSmooth d) (u : Correction) (hu : Core u) :
    Integrable (fun p => ‖pack (transverseAt d u p)‖ ^ 2) halfSpaceMeasure :=
  (memLp_two_iff_integrable_sq_norm (transverse_memLp d hs u hu).1).mp (transverse_memLp d hs u hu)

theorem time_sq_integrable (u : Correction) (hu : Core u) :
    Integrable (fun p => ‖pack (timeDerivative u p)‖ ^ 2) halfSpaceMeasure :=
  (memLp_two_iff_integrable_sq_norm (timeDerivative_memLp u hu).1).mp (timeDerivative_memLp u hu)

/-! ## hN2 on the actual objects -/

theorem pointwise_split (d : Data) (u : Correction) (p : Point) :
    KWAlignedAugmentedSource.density (staticLinear d u p) =
      ‖pack (timeDerivative u p)‖ ^ 2 + ‖pack (transverseAt d u p)‖ ^ 2 +
        2 * @inner ℝ _ _ (pack (timeDerivative u p)) (pack (transverseAt d u p)) := by
  rw [← pack_norm_sq, ← normalize_pack_norm, actual_static_time_split, pack_add, norm_add_sq_real]
  ring

/-- **hN2** as a theorem on the actual objects (review 161 D2 route). -/
theorem hN2_actual (d : Data) (hs : ScalarSmooth d) (u : Correction) (hu : Core u) :
    ‖staticCoreOutput d hs 0 u hu‖ ^ 2 = dtSq u + hSq d u + 2 * cross d u := by
  have hS := static_density_integrable d hs u hu
  have hT := time_sq_integrable u hu
  have hH := transverse_sq_integrable d hs u hu
  have hc : cross d u = ((∫ p, KWAlignedAugmentedSource.density (staticLinear d u p) ∂halfSpaceMeasure)
      - dtSq u - hSq d u) / 2 := by
    unfold cross dtSq hSq
    have e : (fun p => @inner ℝ _ _ (pack (timeDerivative u p)) (pack (transverseAt d u p))) =
        fun p => ((KWAlignedAugmentedSource.density (staticLinear d u p) -
          ‖pack (timeDerivative u p)‖ ^ 2) - ‖pack (transverseAt d u p)‖ ^ 2) / 2 := by
      funext p
      rw [pointwise_split]
      ring
    have h1 : (∫ p, (KWAlignedAugmentedSource.density (staticLinear d u p) -
          ‖pack (timeDerivative u p)‖ ^ 2) - ‖pack (transverseAt d u p)‖ ^ 2 ∂halfSpaceMeasure) =
        (∫ p, KWAlignedAugmentedSource.density (staticLinear d u p) -
          ‖pack (timeDerivative u p)‖ ^ 2 ∂halfSpaceMeasure) -
        ∫ p, ‖pack (transverseAt d u p)‖ ^ 2 ∂halfSpaceMeasure := integral_sub (hS.sub hT) hH
    have h2 : (∫ p, KWAlignedAugmentedSource.density (staticLinear d u p) -
          ‖pack (timeDerivative u p)‖ ^ 2 ∂halfSpaceMeasure) =
        (∫ p, KWAlignedAugmentedSource.density (staticLinear d u p) ∂halfSpaceMeasure) -
        ∫ p, ‖pack (timeDerivative u p)‖ ^ 2 ∂halfSpaceMeasure := integral_sub hS hT
    rw [e, integral_div, h1, h2]
  rw [static_norm_sq, hc]
  ring

/-! ## hSLICE on the actual objects -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- The 146 extension on a core slice is a.e. `Hpt d v` (re-derived from 146:292-297, which sits
inside the existential `extend_of_bound`). -/
theorem Hact_core_ae (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (v : SliceCorrection)
    (hv : SliceCore v) :
    (fun z => Hact d C hB (KWE3JetCarrier121.coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v := by
  have hadd : ∀ v w, SliceCore v → SliceCore w → Hpt d (v + w) = Hpt d v + Hpt d w :=
    fun _ _ hv hw => Hpt_add d hv hw
  have hsmul : ∀ (c : ℝ) v, SliceCore v → Hpt d (c • v) = c • Hpt d v :=
    fun c v _ => Hpt_smul d c v
  have e : Hact d C hB (KWE3JetCarrier121.coreElement v hv) = lift hB v hv := by
    have := ContinuousLinearMap.extend_eq (gC hadd hsmul hB) S.subtypeL S_dense S_unif
      ⟨KWE3JetCarrier121.coreElement v hv, coreElement_mem_S v hv⟩
    rw [Hact, HE3, show KWE3JetCarrier121.coreElement v hv =
      S.subtypeL ⟨KWE3JetCarrier121.coreElement v hv, coreElement_mem_S v hv⟩ from rfl, this]
    exact g_eq hadd hsmul hB _ v hv rfl
  rw [e]
  exact lift_ae hB v hv

theorem Hact_core_norm_sq (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (v : SliceCorrection)
    (hv : SliceCore v) :
    ‖Hact d C hB (KWE3JetCarrier121.coreElement v hv)‖ ^ 2 =
      ∫ z, ‖Hpt d v z‖ ^ 2 ∂spatialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Hact_core_ae d C hB v hv] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

/-- Slice-wise Peetre step at time `t`. -/
theorem slice_le (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (c : ℝ) (hc : 0 ≤ c)
    (hP : ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖) (u : Correction) (hu : Core u) (t : ℝ) :
    ∫ z, spatialDensity (restrictCorrection u t) z ∂spatialMeasure ≤
      c ^ 2 * ∫ z, ‖pack (transverseAt d u (insertTime t z))‖ ^ 2 ∂spatialMeasure := by
  have hv := restrict_core u hu t
  have hX := hP (KWE3JetCarrier121.coreElement _ hv)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
  rw [KWE3JetCarrier121.coreElement_norm_sq, mul_pow, Hact_core_norm_sq] at h2
  have hr : (fun z => ‖pack (transverseAt d u (insertTime t z))‖ ^ 2) =
      fun z => ‖Hpt d (restrictCorrection u t) z‖ ^ 2 := by
    funext z
    rw [transverseAt_restrict]
    rfl
  rw [hr]
  exact h2

/-- **hSLICE** as a theorem on the actual objects. -/
theorem hSLICE_actual (d : Data) (hs : ScalarSmooth d) (C : ℝ) (hB : BoundOn (Hpt d) C) (c : ℝ)
    (hc : 0 ≤ c) (hP : ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖) (u : Correction) (hu : Core u) :
    e3Sq u ≤ c ^ 2 * hSq d u := by
  have hH := transverse_sq_integrable d hs u hu
  unfold e3Sq hSq
  rw [integral_slices _ hH, ← integral_const_mul]
  apply integral_mono (spatial_energy_integrable u hu)
    ((slice_integral_integrable _ hH).const_mul (c ^ 2))
  intro t
  exact slice_le d C hB c hc hP u hu t

/-! ## Primary -/

/-- Explicit constant: `CoreLowerBound d hs.1 0 (max 1 c)` from a Peetre constant `c` of the actual `Hact`. -/
theorem core_lower_bound_bridges_explicit (d : Data) (hs : ScalarData d) (C : ℝ)
    (hB : BoundOn (Hpt d) C) (c : ℝ) (hc : 0 ≤ c) (hP : ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖)
    (hSYM : ∀ u : Correction, Core u → cross d u = 0) :
    CoreLowerBound d hs.1 0 (max 1 c) :=
  core_lower_bound_typed_explicit d hs c hc hN1_actual (hN2_actual d hs.1) hSYM
    (hSLICE_actual d hs.1 C hB c hc hP)

/-- **Primary.** The literal `hcoercive` premise (M3I:17-19) from the four deep inputs only,
typed exactly as in Typed161.lean:105-117. -/
theorem hcoercive_of_deep (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∃ C0 : ℝ, 0 < C0 ∧ CoreLowerBound d hs.1 0 C0 := by
  intro hd hs
  obtain ⟨C, hB⟩ := hBound hd hs
  obtain ⟨c, hc, hP⟩ := h088 C hB (hROOT hd hs C hB)
  exact ⟨max 1 c, lt_of_lt_of_le one_pos (le_max_left 1 c),
    core_lower_bound_bridges_explicit d hs C hB c hc hP (hSYM hd hs)⟩

/-- Consumer check: feeds `conditional_minimum_kw_target_three_inputs` verbatim. -/
theorem minimum_kw_target_of_deep (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWMinimumTargetThreeInputs.conditional_minimum_kw_target_three_inputs d
    (hcoercive_of_deep d hBound hSYM hROOT h088) hannihilator hORD

end KWCoreLowerBoundBridges171

#print axioms KWCoreLowerBoundBridges171.hcoercive_of_deep
#print axioms KWCoreLowerBoundBridges171.core_lower_bound_bridges_explicit
#print axioms KWCoreLowerBoundBridges171.hN2_actual
#print axioms KWCoreLowerBoundBridges171.hSLICE_actual
#print axioms KWCoreLowerBoundBridges171.minimum_kw_target_of_deep
