import Delta351
import ReviewProbe289
set_option autoImplicit false
noncomputable section
namespace KWHGrad651
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootJoin234 KWRootL6Adapter237
open KWRootL1eAdapter247 KWRootWTyping259
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289 KWHGradGT313

/-- The pre-existing scalar barrier supplies all three HGRAD rows through accepted 351. -/
theorem hgrad_of_hBar (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (hGT : GT231) (hBar : HBar d) : HGRAD d :=
  KWHGradGIn351.hgrad_of_scalarEnd_lap d hd hs (scalarEnd_of_hBar d hd.1 hBar) hGT

theorem tailDecay_of_hBar (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (hGT : GT231) (hBar : HBar d) : TailDecay d :=
  tailDecay_of_hgrad_core d (hgrad_of_hBar d hd hs hGT hBar)

/-- The separately requested positivity binder is redundant with ValidData. -/
theorem positive_guard_redundant (d : Data) (hd : ValidData d) : 0 < d.a := hd.1

/-- HBar has a literal model member for every separation parameter, including a=0. -/
theorem hBar_dA (a : ℝ) : HBar (dA a) := by
  refine ⟨4 * a, 0, le_rfl, fun x w y _ _ => ?_⟩
  have he : U3 (dA a) x w y = KWScalarEnd124.u2 x w y := rfl
  rw [he, sub_self, abs_zero]
  simp

/-- The scalar-end residual is NOT reduced merely by renaming it HBar. -/
theorem hBar_of_scalarEnd (d : Data) (hs : ScalarEnd d) : HBar d := by
  obtain ⟨R, A, h4, hb, he, _⟩ := hs
  refine ⟨R, A, h4, fun x w y hy hr => ?_⟩
  exact KWHGradAmp338.h_bound d R A hb he ![0, x, w, y] hy hr

theorem hBar_iff_scalarEnd (d : Data) (ha : 0 < d.a) : HBar d ↔ ScalarEnd d :=
  ⟨scalarEnd_of_hBar d ha, hBar_of_scalarEnd d⟩

theorem hROOT_of_hBar_gt (d : Data)
    (Q : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBar : ValidData d → ScalarData d → HBar d)
    (hGT : KWHGradGT313.GT231)
    (hBaseRest : ∀ hd hs C hB, BaseRest (bindL1f d (Q hd hs C hB)))
    (hEdgesRest : ∀ hd hs C hB,
      EdgesRest3 ((KWCoreLowerBoundTyped161.Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (bindL1f d (Q hd hs C hB)))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
      (Q hd hs C hB).kernel_element_zero X → KWRootJoin234.RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, KWRootJoin234.RealizedZero X → X = 0) :
    KWRootJoin234.HROOT d :=
  KWRootTailDecayHGrad289Review.RP3_hROOT_of_hgrad d Q hBar
    (fun hd hs => hgrad_of_hBar d hd hs hGT (hBar hd hs))
    hBaseRest hEdgesRest hREAL hInj

end KWHGrad651
