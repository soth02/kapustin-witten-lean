/-
Packet 086 lane A: the integer-winding ACTUAL height-derivative law.

This is the packet 076 rotated-height derivative (`KWHeight076.rotated_height_deriv076_R/I`,
charge one) generalised to an arbitrary integer winding index `m`.  Exactly as in the
frozen `Xi084` / `Um086` convention, the angle inside `U065` stays the ORIGINAL longitude
`φ`; the winding index enters only through the scalar phase `cos (m φ) , sin (m φ)`.

The disclosed integer mode law `Mode084 m p r` is an identity on unit normals of positive
height only, so the height derivative is taken LOCALLY on the open interval `(0,1)` via an
eventual equality on a neighbourhood of `h`, never by an ambient `fderiv` equality.

No derivative VALUE is computed here: `du086 / dv086` are by definition the literal
`deriv (fun t => uMer085 p r t j) h`, so `DifferentiableAt` suffices.
-/
import IntegerDerivativeData086

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWHeightM086

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical
open KWDeriv075 KWAssembly075 KWRot076 KWModeRot076 KWActualRot076
open KWActualRot077
open KWInteger084
open KWIntPhys085
open KWData086

/-! ## 1. The two ACTUAL meridian coefficient vectors are differentiable in height -/

/-- The first-field meridian coefficient is literally the accepted meridian trace `F075`
of the smooth ambient slot coefficient. -/
theorem uMer085_eq086 (p : Pair084) (r : ℝ) (k : Fin 24) :
    (fun t : ℝ => uMer085 p r t k)
      = F075 (fun z => sliceCoefficient p.1 z (slot070 k)) r := by
  funext t
  simp [uMer085, re066, F075, X070_apply, Complex.add_re, Complex.mul_re]

/-- The second-field meridian coefficient is literally the accepted meridian trace `F075`
of the smooth ambient slot coefficient. -/
theorem vMer085_eq086 (p : Pair084) (r : ℝ) (k : Fin 24) :
    (fun t : ℝ => vMer085 p r t k)
      = F075 (fun z => sliceCoefficient p.2 z (slot070 k)) r := by
  funext t
  simp [vMer085, im066, F075, X070_apply, Complex.add_im, Complex.mul_im]

/-- **Lane A target 1.**  The first-field meridian coefficient has the literal height
derivative `du086` at every interior height. -/
theorem hasDerivAt_uMer086 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (k : Fin 24) :
    HasDerivAt (fun t : ℝ => uMer085 p r t k) (du086 p r h k) h := by
  have hp' : SliceCore p.1 ∧ SliceCore p.2 := hp
  have hf := KWActualMeridian075.smooth_coeff075 p.1 hp'.1 k
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => uMer085 p r t k) h := by
    rw [uMer085_eq086 p r k]
    exact KWHeight076.differentiableAt_F075_076 hf hh0 hh1 r
  simpa only [du086] using hdiff.hasDerivAt

/-- **Lane A target 2.**  The second-field meridian coefficient has the literal height
derivative `dv086` at every interior height. -/
theorem hasDerivAt_vMer086 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (k : Fin 24) :
    HasDerivAt (fun t : ℝ => vMer085 p r t k) (dv086 p r h k) h := by
  have hp' : SliceCore p.1 ∧ SliceCore p.2 := hp
  have hf := KWActualMeridian075.smooth_coeff075 p.2 hp'.2 k
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => vMer085 p r t k) h := by
    rw [vMer085_eq086 p r k]
    exact KWHeight076.differentiableAt_F075_076 hf hh0 hh1 r
  simpa only [dv086] using hdiff.hasDerivAt

/-! ## 2. The winding-`m` rotated height trace derivative -/

/-- **Lane A target 3 (first field).**  At every integer winding index `m`, the rotated
height trace of the first field's slot `j` is differentiable in height on `(0,1)` with
derivative the winding-`m` phase mixture `Um086` of the two meridian derivative vectors. -/
theorem height086_R (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hm : Mode084 m p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (H076 (fun z => sliceCoefficient p.1 z (slot070 j)) r φ)
      (Um086 m φ (du086 p r h) (dv086 p r h) j) h := by
  have hU := KWHeight076.hasDerivAt_U065_076 (hasDerivAt_uMer086 p hp r hh0 hh1) φ j
  have hV := KWHeight076.hasDerivAt_U065_076 (hasDerivAt_vMer086 p hp r hh0 hh1) φ j
  have hbase : HasDerivAt
      (fun t : ℝ => Um086 m φ (uMer085 p r t) (vMer085 p r t) j)
      (Um086 m φ (du086 p r h) (dv086 p r h) j) h := by
    simpa only [Um086] using
      (hU.const_mul (Real.cos ((m : ℝ) * φ))).sub (hV.const_mul (Real.sin ((m : ℝ) * φ)))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh0 hh1] with t ht
  simp only [H076, Um086]
  exact coeff085_R p r m hm ht.1 ht.2 φ j

/-- **Lane A target 4 (second field).**  The same law for the second field, with the
conjugate phase mixture `Vm086`. -/
theorem height086_I (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hm : Mode084 m p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (H076 (fun z => sliceCoefficient p.2 z (slot070 j)) r φ)
      (Vm086 m φ (du086 p r h) (dv086 p r h) j) h := by
  have hU := KWHeight076.hasDerivAt_U065_076 (hasDerivAt_uMer086 p hp r hh0 hh1) φ j
  have hV := KWHeight076.hasDerivAt_U065_076 (hasDerivAt_vMer086 p hp r hh0 hh1) φ j
  have hbase : HasDerivAt
      (fun t : ℝ => Vm086 m φ (uMer085 p r t) (vMer085 p r t) j)
      (Vm086 m φ (du086 p r h) (dv086 p r h) j) h := by
    simpa only [Vm086] using
      (hU.const_mul (Real.sin ((m : ℝ) * φ))).add (hV.const_mul (Real.cos ((m : ℝ) * φ)))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh0 hh1] with t ht
  simp only [H076, Vm086]
  exact coeff085_I p r m hm ht.1 ht.2 φ j

end KWHeightM086
