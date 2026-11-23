import W259

/-! Job kernel-root-w-typing-lean-259, O4. Binds the 234 carrier `tail_error_16` to
`KWRootL1fGap254.TailDecay d` (Gap254.lean:39) on top of 247's `bindL1e`, AFTER O3
(`KWRootWTyping259.W_fibre`) is compiled (254 D4). `L1f_ENDERR` is discharged from two named
premises: `FRAME` (the missing 086-H = physicalLinear identification, sibling 256; an abstract Prop
here) and `h093` (the accepted-written 093 decay conclusion, stated on the Lean carrier). Both are
guarded by `ValidData d → ScalarData d`. `EdgesRest3` is 247's `EdgesRest2` (Adapter247.lean:81-)
copied verbatim minus the `L1f_ENDERR` field. -/

set_option autoImplicit false

noncomputable section

namespace KWRootWTyping259
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootJoin234 KWRootL6Adapter237
open KWRootL1eAdapter247

/-- `tail_error_16 := TailDecay d`, then 247's `bindL1e`. -/
noncomputable def bindL1f (d : Data) {E : Type} (Q : LeafPreds E) : LeafPreds E :=
  bindL1e d { Q with tail_error_16 := KWRootL1fGap254.TailDecay d }

theorem bindL1f_tail (d : Data) {E : Type} (Q : LeafPreds E) :
    (bindL1f d Q).tail_error_16 = KWRootL1fGap254.TailDecay d := rfl

structure EdgesRest3 {E O : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup O] [Module ℝ O]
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

/-- The `L1f_ENDERR` field at `bindL1f d Q` from FRAME and the 093 input. -/
theorem L1f_ENDERR_on_data (d : Data) (FRAME : Prop) (hF : FRAME) {E : Type} (Q : LeafPreds E)
    (h093 : FRAME → (bindL1f d Q).scalar_end_eta0 → (bindL1f d Q).S1_scalar_eq →
      (bindL1f d Q).poisson_gradient → KWRootL1fGap254.TailDecay d) :
    (bindL1f d Q).scalar_end_eta0 → (bindL1f d Q).S1_scalar_eq → (bindL1f d Q).poisson_gradient →
      (bindL1f d Q).frozen_reconstruction → (bindL1f d Q).tail_error_16 :=
  fun hs h1 hp _ => h093 hF hs h1 hp

theorem rest2_of_rest3 {E O : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup O] [Module ℝ O]
    (H : E →ₗ[ℝ] O) (d : Data) (FRAME : Prop) (hF : FRAME) (Q : LeafPreds E)
    (h093 : FRAME → (bindL1f d Q).scalar_end_eta0 → (bindL1f d Q).S1_scalar_eq →
      (bindL1f d Q).poisson_gradient → KWRootL1fGap254.TailDecay d)
    (hR : EdgesRest3 H (bindL1f d Q)) : EdgesRest2 H (bindL1f d Q) where
  L0_BG := hR.L0_BG
  L0_DIST := hR.L0_DIST
  L0_REG := hR.L0_REG
  L1a_REAL := hR.L1a_REAL
  L1b_SPEC := hR.L1b_SPEC
  L1c_RESC := hR.L1c_RESC
  L1d_MODEL := hR.L1d_MODEL
  L1g_TAIL := hR.L1g_TAIL
  L2a_WEITZ := hR.L2a_WEITZ
  L2b_EXT := hR.L2b_EXT
  L3_TRACE := hR.L3_TRACE
  L4a_ROOTVAN := hR.L4a_ROOTVAN
  L4b_DIV := hR.L4b_DIV
  L4c_LIFT := hR.L4c_LIFT
  L4d_CENT := hR.L4d_CENT
  L5_POS := hR.L5_POS
  L1f_ENDERR := L1f_ENDERR_on_data d FRAME hF Q h093

/-- `hROOT` with S1-S3, L6-ROOT, L1e-SCALEND and L1f-ENDERR bound. Binder diff against
`hROOT_of_leaves_L6_L1e` (Adapter247.lean:139): `hEdgesRest` loses `L1f_ENDERR`
(`EdgesRest2` → `EdgesRest3`); added binders `FRAME`, `hFRAME`, `h093`, both guarded by
`ValidData d → ScalarData d`. `Q` is unchanged; `tail_error_16` is overwritten by `TailDecay d`. -/
theorem hROOT_of_leaves_L6_L1e_L1f (d : Data)
    (Q : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBar : ValidData d → ScalarData d → HBar d)
    (FRAME : Prop) (hFRAME : ValidData d → ScalarData d → FRAME)
    (h093 : ∀ hd hs C hB, FRAME → (bindL1f d (Q hd hs C hB)).scalar_end_eta0 →
      (bindL1f d (Q hd hs C hB)).S1_scalar_eq → (bindL1f d (Q hd hs C hB)).poisson_gradient →
      KWRootL1fGap254.TailDecay d)
    (hBaseRest : ∀ hd hs C hB, BaseRest (bindL1f d (Q hd hs C hB)))
    (hEdgesRest : ∀ hd hs C hB,
      EdgesRest3 ((KWCoreLowerBoundTyped161.Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (bindL1f d (Q hd hs C hB)))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
      (Q hd hs C hB).kernel_element_zero X → KWRootJoin234.RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, KWRootJoin234.RealizedZero X → X = 0) :
    KWRootJoin234.HROOT d :=
  hROOT_of_leaves_L6_L1e d (fun hd hs C hB => { Q hd hs C hB with tail_error_16 := KWRootL1fGap254.TailDecay d })
    hBar hBaseRest
    (fun hd hs C hB => rest2_of_rest3 _ d FRAME (hFRAME hd hs) _ (h093 hd hs C hB) (hEdgesRest hd hs C hB))
    hREAL hInj

end KWRootWTyping259

#print axioms KWRootWTyping259.bindL1f_tail
#print axioms KWRootWTyping259.L1f_ENDERR_on_data
#print axioms KWRootWTyping259.rest2_of_rest3
#print axioms KWRootWTyping259.hROOT_of_leaves_L6_L1e_L1f
