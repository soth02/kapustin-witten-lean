/-
Packet 076 parent module: the ROTATED HEIGHT trace derivative.

The disclosed mode law is an identity on unit normals of positive height only.  It is
therefore differentiated in height *locally on the open interval* `(0,1)`, via an
eventual equality on a neighbourhood of `h`, and never by asserting an ambient
`fderiv` equality.  The literal generator `KWPole065.J065` is a signed coordinate
selector, so `U065 φ` transports `HasDerivAt` coordinatewise with NO new analysis.
-/
import ModeDerivative076

set_option autoImplicit false

noncomputable section

namespace KWHeight076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWRot076 KWModeRot076

/-! ## 1. `J065` and `U065` transport `HasDerivAt` coordinatewise -/

theorem hasDerivAt_J065_076 {g : ℝ → Fin 24 → ℝ} {g' : Fin 24 → ℝ} {t : ℝ}
    (hg : ∀ k : Fin 24, HasDerivAt (fun s => g s k) (g' k) t) (j : Fin 24) :
    HasDerivAt (fun s => J065 (g s) j) (J065 g' j) t := by
  fin_cases j
  · exact hg 21
  · exact hg 22
  · exact hg 23
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact (hg 12).neg
  · exact (hg 13).neg
  · exact (hg 14).neg
  · exact hg 9
  · exact hg 10
  · exact hg 11
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact (hg 0).neg
  · exact (hg 1).neg
  · exact (hg 2).neg

theorem hasDerivAt_U065_076 {g : ℝ → Fin 24 → ℝ} {g' : Fin 24 → ℝ} {t : ℝ}
    (hg : ∀ k : Fin 24, HasDerivAt (fun s => g s k) (g' k) t) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (fun s => U065 φ (g s) j) (U065 φ g' j) t := by
  have h1 := hg j
  have h2 := hasDerivAt_J065_076 hg j
  have h3 := hasDerivAt_J065_076 (fun k => hasDerivAt_J065_076 hg k) j
  simpa only [U065] using
    (h1.add (h2.const_mul (Real.sin φ))).add (h3.const_mul (1 - Real.cos φ))

/-! ## 2. The actual meridian profile coordinates are differentiable in height -/

/-- Differentiability of the meridian trace of a generic smooth ambient scalar; the
generic `f` is essential, higher-order unification fails on a concrete lambda. -/
theorem differentiableAt_F075_076 {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    DifferentiableAt ℝ (F075 f r) h := by
  have hcurve := KWLaneA075.meridian_hasDerivAt hh0 hh1 r
  have hcomp : HasDerivAt (F075 f r)
      (fderiv ℝ f (fun i => r * meridian070 h i) (fun i => r * KWLaneA075.dMer075 h i)) h :=
    ((hf.differentiable (by simp) (fun i => r * meridian070 h i)).hasFDerivAt).comp_hasDerivAt
      h hcurve
  exact hcomp.differentiableAt

theorem hasDerivAt_u067_076 (vR vI : SliceCorrection) (hR : SliceCore vR) (r : ℝ)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (k : Fin 24) :
    HasDerivAt (fun t : ℝ => u067 (traceProfile070 vR vI r) t k)
      (ud067 (traceProfile070 vR vI r) h k) h := by
  have hf := KWActualMeridian075.smooth_coeff075 vR hR k
  have hfun : (fun t : ℝ => u067 (traceProfile070 vR vI r) t k)
      = F075 (fun z => sliceCoefficient vR z (slot070 k)) r :=
    funext fun t => KWAssembly075.u067_eq075 vR vI r t k
  have hdiff : DifferentiableAt ℝ (F075 (fun z => sliceCoefficient vR z (slot070 k)) r) h :=
    differentiableAt_F075_076 hf hh0 hh1 r
  have hval : ud067 (traceProfile070 vR vI r) h k
      = deriv (F075 (fun z => sliceCoefficient vR z (slot070 k)) r) h :=
    KWAssembly075.ud067_eq075 vR vI r h k
  rw [hfun, hval]
  exact hdiff.hasDerivAt

theorem hasDerivAt_v067_076 (vR vI : SliceCorrection) (hI : SliceCore vI) (r : ℝ)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (k : Fin 24) :
    HasDerivAt (fun t : ℝ => v067 (traceProfile070 vR vI r) t k)
      (vd067 (traceProfile070 vR vI r) h k) h := by
  have hf := KWActualMeridian075.smooth_coeff075 vI hI k
  have hfun : (fun t : ℝ => v067 (traceProfile070 vR vI r) t k)
      = F075 (fun z => sliceCoefficient vI z (slot070 k)) r :=
    funext fun t => KWAssembly075.v067_eq075 vR vI r t k
  have hdiff : DifferentiableAt ℝ (F075 (fun z => sliceCoefficient vI z (slot070 k)) r) h :=
    differentiableAt_F075_076 hf hh0 hh1 r
  have hval : vd067 (traceProfile070 vR vI r) h k
      = deriv (F075 (fun z => sliceCoefficient vI z (slot070 k)) r) h :=
    KWAssembly075.vd067_eq075 vR vI r h k
  rw [hfun, hval]
  exact hdiff.hasDerivAt

/-! ## 3. The rotated height trace derivative (local differentiation on `(0,1)`) -/

/-- **Parent height target (first field).** -/
theorem rotated_height_deriv076_R (vR vI : SliceCorrection) (hR : SliceCore vR)
    (hI : SliceCore vI) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (H076 (fun z => sliceCoefficient vR z (slot070 j)) r φ)
      (uPhi076 φ (ud067 (traceProfile070 vR vI r) h)
                 (vd067 (traceProfile070 vR vI r) h) j) h := by
  have hU := hasDerivAt_U065_076 (hasDerivAt_u067_076 vR vI hR r hh0 hh1) φ j
  have hV := hasDerivAt_U065_076 (hasDerivAt_v067_076 vR vI hI r hh0 hh1) φ j
  have hbase : HasDerivAt
      (fun t : ℝ => uPhi076 φ (u067 (traceProfile070 vR vI r) t)
                                (v067 (traceProfile070 vR vI r) t) j)
      (uPhi076 φ (ud067 (traceProfile070 vR vI r) h)
                 (vd067 (traceProfile070 vR vI r) h) j) h := by
    simpa only [uPhi076] using
      (hU.const_mul (Real.cos φ)).sub (hV.const_mul (Real.sin φ))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh0 hh1] with t ht
  exact H076_trace_R vR vI r hm φ j ht.1 ht.2

/-- **Parent height target (second field).** -/
theorem rotated_height_deriv076_I (vR vI : SliceCorrection) (hR : SliceCore vR)
    (hI : SliceCore vI) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (H076 (fun z => sliceCoefficient vI z (slot070 j)) r φ)
      (vPhi076 φ (ud067 (traceProfile070 vR vI r) h)
                 (vd067 (traceProfile070 vR vI r) h) j) h := by
  have hU := hasDerivAt_U065_076 (hasDerivAt_u067_076 vR vI hR r hh0 hh1) φ j
  have hV := hasDerivAt_U065_076 (hasDerivAt_v067_076 vR vI hI r hh0 hh1) φ j
  have hbase : HasDerivAt
      (fun t : ℝ => vPhi076 φ (u067 (traceProfile070 vR vI r) t)
                                (v067 (traceProfile070 vR vI r) t) j)
      (vPhi076 φ (ud067 (traceProfile070 vR vI r) h)
                 (vd067 (traceProfile070 vR vI r) h) j) h := by
    simpa only [vPhi076] using
      (hU.const_mul (Real.sin φ)).add (hV.const_mul (Real.cos φ))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh0 hh1] with t ht
  exact H076_trace_I vR vI r hm φ j ht.1 ht.2

end KWHeight076
