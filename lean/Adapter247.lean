import Adapter237
import ScalarEnd124

/-!
# KERNEL-ROOT-L1E-ADAPTER-Lean (job kernel-root-l1e-adapter-lean-247)

Transcription adapter binding the dag-089 L1e-SCALEND carrier `LeafPreds.scalar_end_eta0` of
`KWRootJoin234` to the accepted leaf `KWScalarEnd124.scalar_end_eta0` at the actual datum `d`.

Coordinates: 124 reads a real `U : ℝ → ℝ → ℝ → ℝ` in `(x, w, y)` with `z = x + i w`; 237 reads
`Uc d z y := U d ![0, z.re, z.im, y]` (237 :29,:32). The reading is `U3 d x w y := Uc d ⟨x, w⟩ y`
(`U3_eq`: definitional, `Complex.mk x w` has `re = x`, `im = w`).

Outcome shape (i-): the 124 barrier `hBar` at `d` (`HBar d`, stated literally on `U3 d` with
`4 * d.a ≤ R₀`) is the one added binder, guarded by `ValidData d → ScalarData d` (review 228 R4).
`S1 d`, `S2 d`, `S3 d` do not yield it at the pin (twin search in controls/closure-receipt.txt).

Carrier (`ScalarEnd d`): the literal 124 conclusion (as in `scalar_end_eta0_exists`) conjoined with
124's accepted `eta0_bddAbove` clause. The clause removes the `Real.iSup` junk value (`iSup` of an
unbounded family is `0`), under which the bare conclusion holds at non-decaying profiles
(compiled in Controls247 `C3_literal_junk`). `ScalarEnd_literal` recovers the bare 124 conclusion.
-/

set_option autoImplicit false

noncomputable section

namespace KWRootL1eAdapter247
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootJoin234 KWRootL6Adapter237
open Filter Topology

/-- The 124 `(x, w, y)` reading of the 237 profile `Uc d`. -/
noncomputable def U3 (d : Data) (x w y : ℝ) : ℝ := Uc d ⟨x, w⟩ y

theorem U3_eq (d : Data) (x w y : ℝ) : U3 d x w y = U d ![0, x, w, y] := rfl

/-- The 124 barrier `hBar` at datum `d` (ScalarEnd124.lean:75, with `a := d.a` and the
constraint `4 * a ≤ R₀` of `scalar_end_eta0_exists` :101-102). -/
def HBar (d : Data) : Prop :=
  ∃ R₀ A : ℝ, 4 * d.a ≤ R₀ ∧ ∀ x w y : ℝ, 0 < y → R₀ ≤ KWScalarEnd124.rad x w y →
    |U3 d x w y - KWScalarEnd124.u2 x w y| ≤ A * R₀ / KWScalarEnd124.rad x w y

/-- The bound L1e carrier: the 124 conclusion at `U3 d` plus the 124 `eta0_bddAbove` clause. -/
def ScalarEnd (d : Data) : Prop :=
  ∃ R₀ A : ℝ, 4 * d.a ≤ R₀ ∧
    (∀ R : ℝ, R₀ ≤ R → BddAbove (Set.range fun p : KWScalarEnd124.endRegion R =>
      |U3 d p.1.1 p.1.2.1 p.1.2.2 - KWScalarEnd124.u2 p.1.1 p.1.2.1 p.1.2.2|)) ∧
    (∀ R : ℝ, R₀ ≤ R → KWScalarEnd124.eta0 (U3 d) R ≤ A * R₀ / R) ∧
    Tendsto (KWScalarEnd124.eta0 (U3 d)) atTop (𝓝 0)

/-- The carrier yields the literal 124 conclusion (`scalar_end_eta0_exists` :103-104). -/
theorem ScalarEnd_literal (d : Data) (h : ScalarEnd d) :
    ∃ R₀ A : ℝ, 4 * d.a ≤ R₀ ∧ (∀ R : ℝ, R₀ ≤ R → KWScalarEnd124.eta0 (U3 d) R ≤ A * R₀ / R) ∧
      Tendsto (KWScalarEnd124.eta0 (U3 d)) atTop (𝓝 0) := by
  obtain ⟨R₀, A, h4, _, hb, ht⟩ := h
  exact ⟨R₀, A, h4, hb, ht⟩

/-- **(1)** `HBar d` and `0 < d.a` give the bound carrier, via the accepted 124 exports. -/
theorem scalarEnd_of_hBar (d : Data) (ha : 0 < d.a) (h : HBar d) : ScalarEnd d := by
  obtain ⟨R₀, A, h4, hB⟩ := h
  have hR₀ : 0 < R₀ := by linarith
  obtain ⟨hb, ht⟩ := KWScalarEnd124.scalar_end_eta0 (U3 d) d.a R₀ A ha h4 hB
  exact ⟨R₀, A, h4, fun R hR => KWScalarEnd124.eta0_bddAbove (U3 d) R₀ A R hR₀ hR hB, hb, ht⟩

/-- **(2)** The L1e carrier bound on top of 237's `bindL6`: all other carriers as in `bindL6`. -/
noncomputable def bindL1e (d : Data) {E : Type} (Q : LeafPreds E) : LeafPreds E :=
  bindL6 d { Q with scalar_end_eta0 := ScalarEnd d }

theorem bindL1e_scalar_end (d : Data) {E : Type} (Q : LeafPreds E) :
    (bindL1e d Q).scalar_end_eta0 = ScalarEnd d := rfl

/-- **(3)** The field `LeafEdges.L1e_SCALEND` of the bound instance, from `HBar d` (and `0 < d.a`).
The premises `S1 d`, `S2 d`, `S3 d` of the edge are not used: the barrier is the named input. -/
theorem L1e_SCALEND_on_data (d : Data) (ha : 0 < d.a) (hBar : HBar d) {E : Type} (Q : LeafPreds E) :
    (bindL1e d Q).S1_scalar_eq → (bindL1e d Q).S2_bounded_log → (bindL1e d Q).S3_boundary →
      (bindL1e d Q).scalar_end_eta0 :=
  fun _ _ _ => scalarEnd_of_hBar d ha hBar

/-- `LeafEdges` with `L6_ROOT` and `L1e_SCALEND` removed (17 fields; 237 `EdgesRest` minus
`L1e_SCALEND`, copied verbatim). -/
structure EdgesRest2 {E O : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup O] [Module ℝ O]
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
  L1f_ENDERR : P.scalar_end_eta0 → P.S1_scalar_eq → P.poisson_gradient →
    P.frozen_reconstruction → P.tail_error_16
  L1g_TAIL : ∀ X, H X = 0 → P.model_iso_common_green → P.tail_error_16 → P.cyl_rescaling →
    P.weak_nullfield_rows X → P.E3_as_yf → P.phys_L2 X
  L2a_WEITZ : P.frozen_reconstruction → P.S1_scalar_eq → P.weitzenbock_15_core
  L2b_EXT : ∀ X, H X = 0 → P.weitzenbock_15_core → P.bg_bounds_012_eq2 → P.E3_def →
    P.weak_nullfield_rows X → P.H1_loc X → P.at_by_zero X ∧ P.reduced_equations X
  L3_TRACE : ∀ X, H X = 0 → P.reduced_equations X → P.smooth_rep X → P.bg_bounds_012_eq2 →
    P.E3_as_yf → P.frozen_reconstruction → P.trace_zero X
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

theorem edgesRest_of_rest2 {E O : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup O] [Module ℝ O]
    (H : E →ₗ[ℝ] O) (d : Data) (ha : 0 < d.a) (hBar : HBar d) (Q : LeafPreds E)
    (hR : EdgesRest2 H (bindL1e d Q)) : EdgesRest H (bindL1e d Q) where
  L0_BG := hR.L0_BG
  L0_DIST := hR.L0_DIST
  L0_REG := hR.L0_REG
  L1a_REAL := hR.L1a_REAL
  L1b_SPEC := hR.L1b_SPEC
  L1c_RESC := hR.L1c_RESC
  L1d_MODEL := hR.L1d_MODEL
  L1e_SCALEND := L1e_SCALEND_on_data d ha hBar Q
  L1f_ENDERR := hR.L1f_ENDERR
  L1g_TAIL := hR.L1g_TAIL
  L2a_WEITZ := hR.L2a_WEITZ
  L2b_EXT := hR.L2b_EXT
  L3_TRACE := hR.L3_TRACE
  L4a_ROOTVAN := hR.L4a_ROOTVAN
  L4b_DIV := hR.L4b_DIV
  L4c_LIFT := hR.L4c_LIFT
  L4d_CENT := hR.L4d_CENT
  L5_POS := hR.L5_POS

/-- **(4)** `hROOT` (Bridges171.lean:230-231 binder type) with S1-S3, L6-ROOT and L1e-SCALEND
bound. Against `hROOT_of_leaves_L6`: `hEdgesRest` loses `L1e_SCALEND`; the one added binder is
`hBar`, guarded by `ValidData d → ScalarData d`. `0 < d.a` comes from `ValidData d`. -/
theorem hROOT_of_leaves_L6_L1e (d : Data)
    (Q : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBar : ValidData d → ScalarData d → HBar d)
    (hBaseRest : ∀ hd hs C hB, BaseRest (bindL1e d (Q hd hs C hB)))
    (hEdgesRest : ∀ hd hs C hB,
      EdgesRest2 ((KWCoreLowerBoundTyped161.Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (bindL1e d (Q hd hs C hB)))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
      (Q hd hs C hB).kernel_element_zero X → KWRootJoin234.RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, KWRootJoin234.RealizedZero X → X = 0) :
    ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥ :=
  hROOT_of_leaves_L6 d (fun hd hs C hB => { Q hd hs C hB with scalar_end_eta0 := ScalarEnd d })
    hBaseRest
    (fun hd hs C hB => edgesRest_of_rest2 _ d hd.1 (hBar hd hs) _ (hEdgesRest hd hs C hB))
    hREAL hInj

/-- The conclusion type of (4) is literally `KWRootJoin234.HROOT d` (the Bridges171 `hROOT` type). -/
theorem hROOT_of_leaves_L6_L1e_is_HROOT (d : Data) :
    KWRootJoin234.HROOT d = ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥ := rfl

end KWRootL1eAdapter247

#check @KWRootL1eAdapter247.L1e_SCALEND_on_data
#print axioms KWRootL1eAdapter247.ScalarEnd_literal
#print axioms KWRootL1eAdapter247.scalarEnd_of_hBar
#print axioms KWRootL1eAdapter247.L1e_SCALEND_on_data
#print axioms KWRootL1eAdapter247.edgesRest_of_rest2
#print axioms KWRootL1eAdapter247.hROOT_of_leaves_L6_L1e
#print axioms KWRootL1eAdapter247.hROOT_of_leaves_L6_L1e_is_HROOT
