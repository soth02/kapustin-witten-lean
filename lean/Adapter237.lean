import Join234
import KernelLeafL6Root126

/-!
# KERNEL-ROOT-L6-ADAPTER-Lean (job kernel-root-l6-adapter-lean-237)

Transcription adapter binding the dag-089 L6-ROOT carrier of `KWRootJoin234.LeafPreds` to the
accepted leaf `KernelLeafL6Root126.root_line_bound_6` at the actual `KWMinimumTarget.S2 d`.

Coordinate change (234 D2): `KWTargetPerturbation.Point` is `Fin 4 → ℝ` with height `p 3`; the
roots of `KWTargetApproximation.distance` sit at `(p 1, p 2) = (center d j, 0)` with
`center d 0 = d.a`, `center d 1 = -d.a`. The leaf's complex variable is `z = p 1 + i p 2`, so
`Uc d z y := U d ![0, z.re, z.im, y]` (the coordinate `p 0` is set to `0`; S2 d holds for every
`p 0`, so any fixed value is a specialization, not an assumption).

Guards (review 228 R4): `hS2_of_S2`, `L6_ROOT_on_data` are unguarded (they use only `S2 d`);
in `hROOT_of_leaves_L6` every new binder is indexed by `(hd : ValidData d) (hs : ScalarData d) C hB`,
except `hInj` (carrier-only, as in 234).
-/

set_option autoImplicit false

noncomputable section

namespace KWRootL6Adapter237
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootJoin234

/-- Point of the half-space over `z = p 1 + i p 2` at height `y` (with `p 0 = 0`). -/
noncomputable def pt (z : ℂ) (y : ℝ) : Point := ![0, z.re, z.im, y]

/-- The leaf's `U : ℂ → ℝ → ℝ` at datum `d`. -/
noncomputable def Uc (d : Data) (z : ℂ) (y : ℝ) : ℝ := U d (pt z y)

theorem pt_one (z : ℂ) (y : ℝ) : pt z y 1 = z.re := rfl
theorem pt_two (z : ℂ) (y : ℝ) : pt z y 2 = z.im := rfl
theorem pt_three (z : ℂ) (y : ℝ) : pt z y 3 = y := rfl

theorem center_zero (d : Data) : center d 0 = d.a := by simp [center]
theorem center_one (d : Data) : center d 1 = -d.a := by simp [center]

theorem norm_sub_ofReal_sq (z : ℂ) (c : ℝ) : ‖z - (c : ℂ)‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem norm_add_ofReal_sq (z : ℂ) (c : ℝ) : ‖z + (c : ℂ)‖ ^ 2 = (z.re + c) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- The distance-product unfolding at `pt z y` (roots `±d.a`). -/
theorem log_arg_eq (d : Data) (z : ℂ) (y : ℝ) :
    y * Real.sqrt (‖z - (d.a : ℂ)‖ ^ 2 + y ^ 2) * Real.sqrt (‖z + (d.a : ℂ)‖ ^ 2 + y ^ 2)
      = pt z y 3 * distanceProduct d (pt z y) := by
  simp only [distanceProduct, distance, pt_one, pt_two, pt_three, center_zero, center_one,
    norm_sub_ofReal_sq, norm_add_ofReal_sq]
  rw [mul_assoc]
  congr 3
  ring

/-- **(1)** `S2 d` gives the `hS2` hypothesis of `root_line_bound_6` at `a := d.a`, `U := Uc d`. -/
theorem hS2_of_S2 (d : Data) (h : S2 d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : ℂ) (y : ℝ), 0 < y →
      |Uc d z y - Real.log (y * Real.sqrt (‖z - (d.a : ℂ)‖ ^ 2 + y ^ 2)
                          * Real.sqrt (‖z + (d.a : ℂ)‖ ^ 2 + y ^ 2))| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := h
  refine ⟨M, hM0, fun z y hy => ?_⟩
  rw [log_arg_eq]
  exact hM (pt z y) hy

/-- The dag-089 L6 conclusion (012 eq.(6)) at datum `d`, on both root lines `±d.a`. -/
noncomputable def RootLine6 (d : Data) : Prop :=
  ∃ M : ℝ, ∀ y : ℝ, 0 < y → y < d.a →
    Real.exp (Uc d (d.a : ℂ) y) ≤ Real.sqrt 5 * d.a * Real.exp M * y ^ 2 ∧
    Real.exp (Uc d (-(d.a : ℂ)) y) ≤ Real.sqrt 5 * d.a * Real.exp M * y ^ 2

/-- **(2)** A `LeafPreds` instance with base carriers S1-S3 bound to `KWMinimumTarget.S1/S2/S3 d`
literally and the L6 conclusion carrier bound to `RootLine6 d`; all other carriers from `Q`. -/
noncomputable def bindL6 (d : Data) {E : Type} (Q : LeafPreds E) : LeafPreds E :=
  { Q with S1_scalar_eq := S1 d, S2_bounded_log := S2 d, S3_boundary := S3 d,
           root_line_bound_6 := RootLine6 d }

/-- **(3)** The field `LeafEdges.L6_ROOT` of the bound instance, from (1) and `root_line_bound_6`. -/
theorem L6_ROOT_on_data (d : Data) {E : Type} (Q : LeafPreds E) :
    (bindL6 d Q).S2_bounded_log → (bindL6 d Q).root_line_bound_6 := by
  intro h
  obtain ⟨M, _, hM⟩ := hS2_of_S2 d h
  exact ⟨M, KernelLeafL6Root126.root_line_bound_6 d.a M (Uc d) hM⟩

/-- `LeafEdges` with the field `L6_ROOT` removed (18 fields, copied verbatim from Join234.lean). -/
structure EdgesRest {E O : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup O] [Module ℝ O]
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

/-- `BaseHolds` with `S1`, `S2`, `S3` removed (discharged by `ScalarData d`). -/
structure BaseRest {E : Type} (P : LeafPreds E) : Prop where
  FRAME : P.frozen_reconstruction
  E3def : P.E3_def
  E3yf : P.E3_as_yf
  Hext : P.H_bounded_ext
  Vbd : P.V_le_C_over_y
  MW43 : P.MW_prop_4_3
  MW921 : P.MW_9_2_1_realization_req
  ellreg : P.interior_elliptic_reg
  poisson : P.poisson_gradient
theorem edges_of_rest {E O : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup O] [Module ℝ O]
    (H : E →ₗ[ℝ] O) (d : Data) (Q : LeafPreds E) (hR : EdgesRest H (bindL6 d Q)) :
    LeafEdges H (bindL6 d Q) where
  L0_BG := hR.L0_BG
  L0_DIST := hR.L0_DIST
  L0_REG := hR.L0_REG
  L1a_REAL := hR.L1a_REAL
  L1b_SPEC := hR.L1b_SPEC
  L1c_RESC := hR.L1c_RESC
  L1d_MODEL := hR.L1d_MODEL
  L1e_SCALEND := hR.L1e_SCALEND
  L1f_ENDERR := hR.L1f_ENDERR
  L1g_TAIL := hR.L1g_TAIL
  L2a_WEITZ := hR.L2a_WEITZ
  L2b_EXT := hR.L2b_EXT
  L3_TRACE := hR.L3_TRACE
  L6_ROOT := L6_ROOT_on_data d Q
  L4a_ROOTVAN := hR.L4a_ROOTVAN
  L4b_DIV := hR.L4b_DIV
  L4c_LIFT := hR.L4c_LIFT
  L4d_CENT := hR.L4d_CENT
  L5_POS := hR.L5_POS

theorem base_of_rest (d : Data) (hs : ScalarData d) {E : Type} (Q : LeafPreds E)
    (hR : BaseRest (bindL6 d Q)) : BaseHolds (bindL6 d Q) :=
  ⟨hs.2.1, hs.2.2.1, hs.2.2.2, hR.FRAME, hR.E3def, hR.E3yf, hR.Hext, hR.Vbd, hR.MW43, hR.MW921,
    hR.ellreg, hR.poisson⟩

/-- **(4)** `hROOT` (Bridges171.lean:230-231 binder type) with S1-S3 and L6-ROOT bound: remaining
binders are the free carriers `Q`, the 9 other base facts, the 18 other edges, hREAL and hInj. -/
theorem hROOT_of_leaves_L6 (d : Data)
    (Q : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBaseRest : ∀ hd hs C hB, BaseRest (bindL6 d (Q hd hs C hB)))
    (hEdgesRest : ∀ hd hs C hB,
      EdgesRest ((KWCoreLowerBoundTyped161.Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (bindL6 d (Q hd hs C hB)))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
      (Q hd hs C hB).kernel_element_zero X → KWRootJoin234.RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, KWRootJoin234.RealizedZero X → X = 0) :
    ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥ :=
  KWRootJoin234.hROOT_of_leaves d (fun hd hs C hB => bindL6 d (Q hd hs C hB))
    (fun hd hs C hB => base_of_rest d hs _ (hBaseRest hd hs C hB))
    (fun hd hs C hB => edges_of_rest _ d _ (hEdgesRest hd hs C hB)) hREAL hInj

/-- The conclusion is literally `KWRootJoin234.HROOT d` (the Bridges171 `hROOT` binder type). -/
theorem hROOT_of_leaves_L6_is_HROOT (d : Data) : (∀ Q hBR hER hREAL hInj,
    @hROOT_of_leaves_L6 d Q hBR hER hREAL hInj = @hROOT_of_leaves_L6 d Q hBR hER hREAL hInj) ∧
    (KWRootJoin234.HROOT d = ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥) := ⟨fun _ _ _ _ _ => rfl, rfl⟩

end KWRootL6Adapter237

#print axioms KWRootL6Adapter237.hS2_of_S2
#print axioms KWRootL6Adapter237.L6_ROOT_on_data
#print axioms KWRootL6Adapter237.edges_of_rest
#print axioms KWRootL6Adapter237.base_of_rest
#print axioms KWRootL6Adapter237.hROOT_of_leaves_L6
