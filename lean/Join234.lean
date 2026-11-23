import Bridges171

/-!
# KERNEL-ROOT-JOIN-Lean (job kernel-root-join-lean-234): hypothesis-first ROOT join

`hROOT` of `KWCoreLowerBoundBridges171.minimum_kw_target_of_deep` (Bridges171.lean:230-231) from
named Props for the 20 dag-089 leaves (dag.json `leaves`), realize injectivity (R121:39) and the
real-coefficient transfer (R111:42, R226 D1).

Layering (L-26d4529eb8f5): the leaf conclusions are abstracted carriers (`LeafPreds E`), one field
per dag-089 conclusion name; the leaf implications are the fields of `LeafEdges`, each copying the
dag-089 `hyp -> concl` line. Base facts of the dag `base` block are `BaseHolds`. The ROOT edge is
the only step with a concrete Lean conclusion: complex kernel-element zero (`kzC`, L5-POS)
--(hREAL, R111:42)--> realized field zero (`Null`) --(hInj, R121:39)--> `X = 0`.

Guards (review 228 R4): in `hROOT_of_leaves` the leaf predicates, base facts, edges and hREAL are
indexed by `(_hd : ValidData d) (_hs : ScalarData d) C hB`, i.e. guarded by both; `hInj` is a
statement about the carrier `E3` only and is unguarded.
-/

set_option autoImplicit false

noncomputable section

namespace KWRootJoin234
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3EnergyCarrier KWA2CoreSobolev KWA3CoreCoerciveUniqueness
open KWA3StaticTimeSplit KWA3OutputL2 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWA3SliceEnergy KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetEnergy
open KWA3NormIntegrals KWA3CoreIBP KWCoreLowerBoundTyped161
open KWA1Operator
open MeasureTheory Filter

/-- The dag-089 conclusions as abstracted carriers. Base-block names first (dag `base`), then one
field per leaf conclusion; per-kernel-element conclusions take the element `X : E`. -/
structure LeafPreds (E : Type) where
  -- dag base block
  S1_scalar_eq : Prop
  S2_bounded_log : Prop
  S3_boundary : Prop
  frozen_reconstruction : Prop
  E3_def : Prop
  E3_as_yf : Prop
  H_bounded_ext : Prop
  V_le_C_over_y : Prop
  MW_prop_4_3 : Prop
  MW_9_2_1_realization_req : Prop
  interior_elliptic_reg : Prop
  poisson_gradient : Prop
  -- background-level leaf conclusions
  bg_bounds_012_eq2 : Prop
  angular_realization_B2 : Prop
  spec_gap_A : Prop
  cyl_rescaling : Prop
  model_iso_common_green : Prop
  scalar_end_eta0 : Prop
  tail_error_16 : Prop
  weitzenbock_15_core : Prop
  root_line_bound_6 : Prop
  -- kernel-element leaf conclusions
  weak_nullfield_rows : E → Prop
  H1_loc : E → Prop
  smooth_rep : E → Prop
  pointwise_est_012_eq3 : E → Prop
  phys_L2 : E → Prop
  at_by_zero : E → Prop
  reduced_equations : E → Prop
  trace_zero : E → Prop
  beta_roots_zero : E → Prop
  noncentral_hol_lift : E → Prop
  noncentral_lift_E3 : E → Prop
  full_param_E3 : E → Prop
  /-- L5-POS conclusion, complex level (R115:39 "every complex w in E3"): the complexified
  kernel element `X + i0` has zero field. -/
  kernel_element_zero : E → Prop

/-- dag-089 `base` block (S1-S3, FRAME, ACC086.E3, ACC086.H, imports). -/
structure BaseHolds {E : Type} (P : LeafPreds E) : Prop where
  S1 : P.S1_scalar_eq
  S2 : P.S2_bounded_log
  S3 : P.S3_boundary
  FRAME : P.frozen_reconstruction
  E3def : P.E3_def
  E3yf : P.E3_as_yf
  Hext : P.H_bounded_ext
  Vbd : P.V_le_C_over_y
  MW43 : P.MW_prop_4_3
  MW921 : P.MW_9_2_1_realization_req
  ellreg : P.interior_elliptic_reg
  poisson : P.poisson_gradient

/-- The 19 non-ROOT dag-089 leaves, each copying its dag.json `hyp -> concl` line. Kernel-element
leaves are quantified over `X` with `H X = 0` (dag ROOT: "universal generalization over v in E3
with Hv=0"). -/
structure LeafEdges {E O : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup O] [Module ℝ O]
    (H : E →ₗ[ℝ] O) (P : LeafPreds E) : Prop where
  L0_BG : P.S1_scalar_eq → P.S2_bounded_log → P.frozen_reconstruction → P.poisson_gradient →
    P.bg_bounds_012_eq2
  L0_DIST : ∀ X, H X = 0 → P.H_bounded_ext → P.V_le_C_over_y → P.E3_def → P.bg_bounds_012_eq2 →
    P.weak_nullfield_rows X ∧ P.H1_loc X
  L0_REG : ∀ X, H X = 0 → P.weak_nullfield_rows X → P.H1_loc X → P.V_le_C_over_y →
    P.S1_scalar_eq → P.interior_elliptic_reg → P.smooth_rep X ∧ P.pointwise_est_012_eq3 X
  L1a_REAL : P.frozen_reconstruction → P.MW_9_2_1_realization_req → P.angular_realization_B2
  L1b_SPEC : P.angular_realization_B2 → P.MW_prop_4_3 → P.spec_gap_A
  L1c_RESC : P.angular_realization_B2 → P.E3_def → P.cyl_rescaling
  L1d_MODEL : P.spec_gap_A → P.cyl_rescaling → P.model_iso_common_green
  L1e_SCALEND : P.S1_scalar_eq → P.S2_bounded_log → P.S3_boundary → P.scalar_end_eta0
  L1f_ENDERR : P.scalar_end_eta0 → P.S1_scalar_eq → P.poisson_gradient →
    P.frozen_reconstruction → P.tail_error_16
  L1g_TAIL : ∀ X, H X = 0 → P.model_iso_common_green → P.tail_error_16 → P.cyl_rescaling →
    P.weak_nullfield_rows X → P.E3_as_yf → P.phys_L2 X
  L2a_WEITZ : P.frozen_reconstruction → P.S1_scalar_eq → P.weitzenbock_15_core
  L2b_EXT : ∀ X, H X = 0 → P.weitzenbock_15_core → P.bg_bounds_012_eq2 → P.E3_def →
    P.weak_nullfield_rows X → P.H1_loc X → P.at_by_zero X ∧ P.reduced_equations X
  L3_TRACE : ∀ X, H X = 0 → P.reduced_equations X → P.smooth_rep X → P.bg_bounds_012_eq2 →
    P.E3_as_yf → P.frozen_reconstruction → P.trace_zero X
  L6_ROOT : P.S2_bounded_log → P.root_line_bound_6
  L4a_ROOTVAN : ∀ X, H X = 0 → P.reduced_equations X → P.pointwise_est_012_eq3 X →
    P.smooth_rep X → P.trace_zero X → P.root_line_bound_6 → P.bg_bounds_012_eq2 →
    P.beta_roots_zero X
  L4b_DIV : ∀ X, H X = 0 → P.beta_roots_zero X → P.trace_zero X → P.smooth_rep X →
    P.reduced_equations X → P.frozen_reconstruction → P.noncentral_hol_lift X
  L4c_LIFT : ∀ X, H X = 0 → P.noncentral_hol_lift X → P.phys_L2 X → P.bg_bounds_012_eq2 →
    P.pointwise_est_012_eq3 X → P.noncentral_lift_E3 X
  L4d_CENT : ∀ X, H X = 0 → P.noncentral_lift_E3 X → P.phys_L2 X → P.bg_bounds_012_eq2 →
    P.reduced_equations X → P.full_param_E3 X
  L5_POS : ∀ X, H X = 0 → P.full_param_E3 X → P.weak_nullfield_rows X → P.bg_bounds_012_eq2 →
    P.E3_def → P.kernel_element_zero X

/-- The dag-089 chain up to L5-POS, for one kernel element. -/
theorem kernel_element_zero_of_leaves {E O : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup O] [Module ℝ O] (H : E →ₗ[ℝ] O) (P : LeafPreds E) (hB : BaseHolds P)
    (hE : LeafEdges H P) (X : E) (hX : H X = 0) : P.kernel_element_zero X := by
  have bg := hE.L0_BG hB.S1 hB.S2 hB.FRAME hB.poisson
  obtain ⟨rows, h1⟩ := hE.L0_DIST X hX hB.Hext hB.Vbd hB.E3def bg
  obtain ⟨sm, pw⟩ := hE.L0_REG X hX rows h1 hB.Vbd hB.S1 hB.ellreg
  have b2 := hE.L1a_REAL hB.FRAME hB.MW921
  have spec := hE.L1b_SPEC b2 hB.MW43
  have cyl := hE.L1c_RESC b2 hB.E3def
  have iso := hE.L1d_MODEL spec cyl
  have eta := hE.L1e_SCALEND hB.S1 hB.S2 hB.S3
  have tail := hE.L1f_ENDERR eta hB.S1 hB.poisson hB.FRAME
  have l2 := hE.L1g_TAIL X hX iso tail cyl rows hB.E3yf
  have w15 := hE.L2a_WEITZ hB.FRAME hB.S1
  obtain ⟨_, red⟩ := hE.L2b_EXT X hX w15 bg hB.E3def rows h1
  have tr := hE.L3_TRACE X hX red sm bg hB.E3yf hB.FRAME
  have r6 := hE.L6_ROOT hB.S2
  have br := hE.L4a_ROOTVAN X hX red pw sm tr r6 bg
  have hol := hE.L4b_DIV X hX br tr sm red hB.FRAME
  have lift := hE.L4c_LIFT X hX hol l2 bg pw
  have fp := hE.L4d_CENT X hX lift l2 bg red
  exact hE.L5_POS X hX fp rows bg hB.E3def

/-- **ROOT join, abstract carriers.** dag ROOT (`kernel_element_zero -> ker_E3_H_eq_0`) plus the
real-coefficient transfer `hREAL` and injectivity of the realization `hInj`. -/
theorem root_join_abstract {E O : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup O] [Module ℝ O] (H : E →ₗ[ℝ] O) (P : LeafPreds E) (Null : E → Prop)
    (hB : BaseHolds P) (hE : LeafEdges H P)
    (hREAL : ∀ X, H X = 0 → P.kernel_element_zero X → Null X)
    (hInj : ∀ X, Null X → X = 0) : LinearMap.ker H = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun X hX =>
    hInj X (hREAL X hX (kernel_element_zero_of_leaves H P hB hE X hX))

/-- The realized field `v = y f` of `X : E3` vanishes a.e. (the "w = 0" of R115:43). -/
def RealizedZero (X : KWE3JetCarrier121.E3) : Prop :=
  KWE3JetCarrier121.realize X =ᵐ[KWA3SliceMeasure.spatialMeasure] 0

/-- The literal `hROOT` binder type of `minimum_kw_target_of_deep` (Bridges171.lean:230-231). -/
def HROOT (d : Data) : Prop :=
  ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
    LinearMap.ker (Hact d C hB) = ⊥

/-- **Primary.** `hROOT` from the named leaf Props on the actual `Hact d C hB`. -/
theorem hROOT_of_leaves (d : Data)
    (P : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : BoundOn (Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBase : ∀ hd hs C hB, BaseHolds (P hd hs C hB))
    (hEdges : ∀ hd hs C hB,
      LeafEdges ((Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (P hd hs C hB))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), Hact d C hB X = 0 →
      (P hd hs C hB).kernel_element_zero X → RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, RealizedZero X → X = 0) :
    ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥ := by
  intro hd hs C hB
  exact root_join_abstract _ (P hd hs C hB) RealizedZero (hBase hd hs C hB) (hEdges hd hs C hB)
    (hREAL hd hs C hB) hInj

/-- C2, consumer use: the join feeds the `hROOT` slot of `minimum_kw_target_of_deep` verbatim. -/
theorem minimum_kw_target_of_leaves (d : Data)
    (hBound : ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, Core u → cross d u = 0)
    (P : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : BoundOn (Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBase : ∀ hd hs C hB, BaseHolds (P hd hs C hB))
    (hEdges : ∀ hd hs C hB,
      LeafEdges ((Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (P hd hs C hB))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), Hact d C hB X = 0 →
      (P hd hs C hB).kernel_element_zero X → RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, RealizedZero X → X = 0)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : KWE3JetCarrier121.E3, ‖X‖ ≤ c * ‖Hact d C hB X‖)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWCoreLowerBoundBridges171.minimum_kw_target_of_deep d hBound hSYM
    (hROOT_of_leaves d P hBase hEdges hREAL hInj) h088 hannihilator hORD

end KWRootJoin234

#print axioms KWRootJoin234.kernel_element_zero_of_leaves
#print axioms KWRootJoin234.root_join_abstract
#print axioms KWRootJoin234.hROOT_of_leaves
#print axioms KWRootJoin234.minimum_kw_target_of_leaves
