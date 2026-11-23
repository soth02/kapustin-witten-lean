import HGrad289
import Consumer289

/-! Review-local probe for kernel-root-taildecay-hgrad-lean-289 (not part of the submission).
RP1: every hypothesis of the card theorem holds jointly at `dA 1` (ScalarEnd via the accepted
247 `scalarEnd_of_hBar`). RP2: kernel-checked application of `h093_of_hgrad` into the accepted
`L1f_ENDERR_frame281`. RP3: kernel-checked application into `hROOT_of_leaves_L6_L1e_L1f`
(Bind259.lean:92) with `FRAME := FRAME281 d`, `h093` replaced by a guarded `HGRAD` binder. -/

set_option autoImplicit false

noncomputable section

namespace KWRootTailDecayHGrad289Review
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootJoin234 KWRootL6Adapter237
open KWRootL1eAdapter247 KWRootWTyping259
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289

theorem RP1_joint_dA1 :
    ScalarEnd (dA 1) ∧ KWRootFrame281.FRAME281 (dA 1) ∧ HGRAD (dA 1) ∧ TailDecay (dA 1) := by
  have hS : ScalarEnd (dA 1) := by
    apply scalarEnd_of_hBar (dA 1) (by show (0 : ℝ) < 1; norm_num)
    refine ⟨4, 0, by show 4 * (1 : ℝ) ≤ 4; norm_num, fun x w y _ _ => ?_⟩
    have h : U3 (dA 1) x w y = KWScalarEnd124.u2 x w y := rfl
    rw [h, sub_self, abs_zero]; simp
  exact ⟨hS, KWRootFrame281.frame281 _, hgrad_dA 1,
    tailDecay_of_scalarEnd_hgrad (dA 1) hS (KWRootFrame281.frame281 _) (hgrad_dA 1)⟩

theorem RP2_seam_frame281 (d : Data) {E : Type} (Q : LeafPreds E) (hG : HGRAD d) :
    (bindL1f d Q).scalar_end_eta0 → (bindL1f d Q).S1_scalar_eq → (bindL1f d Q).poisson_gradient →
      (bindL1f d Q).frozen_reconstruction → (bindL1f d Q).tail_error_16 :=
  KWRootFrame281.L1f_ENDERR_frame281 d Q (KWRootTailDecayHGrad289Consumer.h093_of_hgrad d Q hG)

theorem RP3_hROOT_of_hgrad (d : Data)
    (Q : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBar : ValidData d → ScalarData d → HBar d)
    (hG : ValidData d → ScalarData d → HGRAD d)
    (hBaseRest : ∀ hd hs C hB, BaseRest (bindL1f d (Q hd hs C hB)))
    (hEdgesRest : ∀ hd hs C hB,
      EdgesRest3 ((KWCoreLowerBoundTyped161.Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (bindL1f d (Q hd hs C hB)))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
      (Q hd hs C hB).kernel_element_zero X → KWRootJoin234.RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, KWRootJoin234.RealizedZero X → X = 0) :
    KWRootJoin234.HROOT d :=
  hROOT_of_leaves_L6_L1e_L1f d Q hBar (KWRootFrame281.FRAME281 d) (fun _ _ => KWRootFrame281.frame281 d)
    (fun hd hs C hB => KWRootTailDecayHGrad289Consumer.h093_of_hgrad d (Q hd hs C hB) (hG hd hs))
    hBaseRest hEdgesRest hREAL hInj

end KWRootTailDecayHGrad289Review
