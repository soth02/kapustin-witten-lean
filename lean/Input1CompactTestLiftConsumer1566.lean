import Input1CompactTestLift1566
import Mathlib.Analysis.Complex.Basic

/-! Importing consumer of `Input1CompactTestLift1566.compact_test_lift` (card CompactTestLift, 1566).
The first theorem requests the literal target at arbitrary `F, hF, hcompact, hsupp` with no new
binder.  The component corollaries realize the real and imaginary components `Re ψ • v`,
`Im ψ • v` of a complex compact chart test (the form used by consumer 1563); density
multiplication, square testing and density substitution are not addressed here. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace Input1CompactTestLiftConsumer1566
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

theorem consumer_compact_test_lift (F : E → V) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (hsupp : tsupport F ⊆ B) :
    ∃ φ : Core, ∀ z : B, φ.val (graph z) = F z.val :=
  Input1CompactTestLift1566.compact_test_lift F hF hcompact hsupp

theorem re_component_lift (ψ : E → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ B) (v : V) :
    ∃ φ : Core, ∀ z : B, φ.val (graph z) = (ψ z.val).re • v := by
  have hre : ContDiff ℝ ∞ (fun x => (ψ x).re) := Complex.reCLM.contDiff.comp hψ
  have hcre : HasCompactSupport (fun x => (ψ x).re) := hc.comp_left Complex.zero_re
  apply consumer_compact_test_lift (fun x => (ψ x).re • v) (hre.smul contDiff_const)
    (hcre.smul_right (f' := fun _ => v))
  exact (tsupport_smul_subset_left (fun x => (ψ x).re) (fun _ => v)).trans
    ((closure_mono (Function.support_comp_subset (g := Complex.re) Complex.zero_re ψ)).trans hs)

theorem im_component_lift (ψ : E → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ B) (v : V) :
    ∃ φ : Core, ∀ z : B, φ.val (graph z) = (ψ z.val).im • v := by
  have him : ContDiff ℝ ∞ (fun x => (ψ x).im) := Complex.imCLM.contDiff.comp hψ
  have hcim : HasCompactSupport (fun x => (ψ x).im) := hc.comp_left Complex.zero_im
  apply consumer_compact_test_lift (fun x => (ψ x).im • v) (him.smul contDiff_const)
    (hcim.smul_right (f' := fun _ => v))
  exact (tsupport_smul_subset_left (fun x => (ψ x).im) (fun _ => v)).trans
    ((closure_mono (Function.support_comp_subset (g := Complex.im) Complex.zero_im ψ)).trans hs)

end Input1CompactTestLiftConsumer1566
