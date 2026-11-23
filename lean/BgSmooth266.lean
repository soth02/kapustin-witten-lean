import MinimumTarget
import A3SliceCore
import Mathlib.Analysis.Calculus.Deriv.Pi

set_option autoImplicit false
open scoped ContDiff
open Set
open KWStaticKWAlgebra KWStaticKWDerivatives KWStaticKWReconstruction
open KWTargetApproximation KWA3StaticSlices

namespace KWBgSmooth258

/-- The actual total coordinate derivative agrees with the derivative in a
fixed direction at every point of an open smoothness domain. -/
theorem coordDeriv_smooth (f : KWStaticKWDerivatives.Point → ℝ)
    (s : Set KWStaticKWDerivatives.Point) (ho : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (axis : Fin 4) :
    ContDiffOn ℝ ∞ (fun p => coordDeriv f p axis) s := by
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen ho (by simp)
  apply (hdf.clm_apply (contDiffOn_const :
    ContDiffOn ℝ ∞ (fun _ : KWStaticKWDerivatives.Point => Pi.single axis (1 : ℝ)) s)).congr
  intro p hp
  have hd : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hp)
  have hu := hd.hasFDerivAt.comp_hasDerivAt_of_eq (p axis)
    (hasDerivAt_update p axis (p axis)) (by simp)
  simpa only [coordDeriv, slice, Function.comp_def] using hu.deriv

/-- This is the only analytic hypothesis consumed: scalar smoothness, with
no scalar PDE, asymptotic, cutoff, or background-existence premise. -/
theorem smooth_from_scalar (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) :
    ContDiffOn ℝ ∞ (staticSliceBackground d).1 KWA3SliceCore.spatialH ∧
    ContDiffOn ℝ ∞ (staticSliceBackground d).2 KWA3SliceCore.spatialH := by
  let S : Set KWStaticKWDerivatives.Point := {p | 0 < p 3}
  have ho : IsOpen S := isOpen_lt continuous_const (continuous_apply 3)
  have hsp : ContDiff ℝ ∞ KWScalarCoordinateBridge.spatialPoint :=
    (contDiff_apply ℝ ℝ (1 : Fin 4)).prodMk
      ((contDiff_apply ℝ ℝ (2 : Fin 4)).prodMk (contDiff_apply ℝ ℝ (3 : Fin 4)))
  have hu : ContDiffOn ℝ ∞ (U d) S :=
    hs.comp hsp.contDiffOn (fun _ hp => hp)
  have hg (j : Fin 3) : ContDiffOn ℝ ∞ (gradient (U d) j) S :=
    coordDeriv_smooth (U d) S ho hu j.succ
  have he : ContDiffOn ℝ ∞ (fun p => Real.exp (-U d p)) S := hu.neg.exp
  have hx : ContDiff ℝ ∞ (fun p : KWStaticKWDerivatives.Point => p 1) :=
    contDiff_apply ℝ ℝ 1
  have hw : ContDiff ℝ ∞ (fun p : KWStaticKWDerivatives.Point => p 2) :=
    contDiff_apply ℝ ℝ 2
  have hPr : ContDiff ℝ ∞ (Pr d) := by
    convert ((hx.sub (contDiff_const : ContDiff ℝ ∞ (fun _ => d.a))).mul
      (hx.add (contDiff_const : ContDiff ℝ ∞ (fun _ => d.a)))).sub (hw.mul hw) using 1
    funext p
    simp [Pr, roots, KWScalarCoordinateBridge.polyRe,
      KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
      Complex.mul_re, Complex.mul_im]
  have hPi : ContDiff ℝ ∞ (KWTargetApproximation.Pi d) := by
    convert ((hx.sub (contDiff_const : ContDiff ℝ ∞ (fun _ => d.a))).mul hw).add
      (hw.mul (hx.add (contDiff_const : ContDiff ℝ ∞ (fun _ => d.a)))) using 1
    funext p
    simp [KWTargetApproximation.Pi, roots, KWScalarCoordinateBridge.polyIm,
      KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
      Complex.mul_re, Complex.mul_im]
  have hA : ContDiffOn ℝ ∞ (connection (U d)) S := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro k
    fin_cases i <;> fin_cases k <;>
      simp [connection, reconstructedA, staticA] <;>
      first | exact contDiffOn_const | exact hg _ | exact (hg _).neg
  have hP : ContDiffOn ℝ ∞ (higgs (U d) (Pr d) (KWTargetApproximation.Pi d)) S := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro k
    fin_cases i <;> fin_cases k <;>
      simp [higgs, reconstructedPhi, staticPhi] <;>
      first
      | exact contDiffOn_const
      | exact hg _
      | exact he.mul hPr.contDiffOn
      | exact he.mul hPi.contDiffOn
      | exact he.neg.mul hPi.contDiffOn
      | exact (he.mul hPi.contDiffOn).neg
  have hi : ContDiffOn ℝ ∞ (insertTime 0) KWA3SliceCore.spatialH :=
    (KWA3SliceCore.insertTime_smooth 0).contDiffOn
  have hm : MapsTo (insertTime 0) KWA3SliceCore.spatialH S := fun _ hp => hp
  exact ⟨hA.comp hi hm, hP.comp hi hm⟩

/-- Planner kernel/009/U4b, verbatim guarded target. -/
theorem bg_smooth (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d) :
    ContDiffOn ℝ ∞ (KWA3StaticSlices.staticSliceBackground d).1 KWA3SliceCore.spatialH ∧
    ContDiffOn ℝ ∞ (KWA3StaticSlices.staticSliceBackground d).2 KWA3SliceCore.spatialH :=
  smooth_from_scalar d hs.1

end KWBgSmooth258
