import KerRealSeamBLemma1Reduction1189
import KerRealSeamBPortContract1183
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Check unit (1189 U5): contract statement match, binder checks, f = 0 non-vacuity, prints.
Only this unit imports the 1183 contract (statement skeleton, not a supplier). -/

set_option autoImplicit false

namespace KerRealSeamBLemma1Reduction1189Check

open KerRealSeamBLemma1Reduction1189

/-- The restated `Fibre1172ii` is the contract's, definitionally. -/
theorem fibre_restatement_match1189 (f : KWJoinObjects796.Field) :
    KerRealSeamBPort1183.Fibre1172ii f ↔ KerRealSeamBLemma1Reduction1189.Fibre1172ii f := Iff.rfl

/-- Contract statement match (hypothesis-first): the single residual gives the literal contract `U5_stmt`;
every explicit binder of the delivered theorem is applied positionally. -/
theorem u5_stmt_of_param1189 : ParamPrimitiveSmooth1189 → KerRealSeamBPort1183.U5_stmt :=
  fun hP f hf hF y1 hy1 hsec => seamB_pairSmooth_of_section_of_param1189 hP f hf hF y1 hy1 hsec

/-- `sliceE 0` is constant. -/
theorem sliceE_zero1189 :
    sliceE (0 : KWJoinObjects796.Field) = fun _ => KWJoinObjects796.pair 0 0 := by
  funext q
  simp [sliceE, KWJoinObjects796.co]

/-- `hf` at `f = 0`. -/
theorem hf_zero1189 :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (0 : KWJoinObjects796.Field) KWA3SliceCore.spatialH := by
  first
    | exact contDiffOn_const
    | exact (contDiff_zero_fun).contDiffOn

/-- `Fibre1172ii` at `f = 0` (re-proved; the contract's `fibre1172ii_zero` is not imported as a supplier). -/
theorem fibre_zero1189 : KerRealSeamBLemma1Reduction1189.Fibre1172ii (0 : KWJoinObjects796.Field) := by
  intro q y _
  have e : (fun s : ℝ => KWJoinObjects796.pair
      (KWJoinObjects796.co 2 3 (0 : KWJoinObjects796.Field) (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint))
      (KWJoinObjects796.co 2 2 (0 : KWJoinObjects796.Field) (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint))) =
      fun _ => KWJoinObjects796.pair 0 0 := by
    funext s
    simp [KWJoinObjects796.co]
  rw [e]
  exact intervalIntegrable_const

/-- `hsec` at `f = 0`, any height. -/
theorem section_zero1189 (y1 : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun q : Fin 2 → ℝ =>
        KWJoinObjects796.phi (0 : KWJoinObjects796.Field) (![q 0, q 1, y1] : KWA3StaticSlices.SpatialPoint)) := by
  have e : (fun q : Fin 2 → ℝ =>
      KWJoinObjects796.phi (0 : KWJoinObjects796.Field) (![q 0, q 1, y1] : KWA3StaticSlices.SpatialPoint)) =
      fun _ => ∫ _ in (0 : ℝ)..y1, KWJoinObjects796.pair 0 0 := by
    funext q
    rw [phi_eq_primitive1189, sliceE_zero1189]
    rfl
  rw [e]
  exact contDiff_const

/-- Full-instance non-vacuity of the f-binders: every binder of the delivered theorem is discharged at `f = 0`,
`y1 = 1`, except the residual itself. -/
theorem nonvacuous_zero1189 (hP : ParamPrimitiveSmooth1189) :
    KWSequential713.PairSmooth (KWJoinObjects796.phi (0 : KWJoinObjects796.Field)) :=
  seamB_pairSmooth_of_section_of_param1189 hP 0 hf_zero1189 fibre_zero1189 1 one_pos (section_zero1189 1)

/-- The same instance through the literal contract statement. -/
theorem nonvacuous_zero_contract1189 (hP : ParamPrimitiveSmooth1189) :
    KWSequential713.PairSmooth (KWJoinObjects796.phi (0 : KWJoinObjects796.Field)) :=
  u5_stmt_of_param1189 hP 0 hf_zero1189 fibre_zero1189 1 one_pos (section_zero1189 1)

end KerRealSeamBLemma1Reduction1189Check

set_option pp.fullNames true in
#check @KerRealSeamBLemma1Reduction1189.seamB_pairSmooth_of_section_of_param1189
set_option pp.fullNames true in
#print KerRealSeamBLemma1Reduction1189.ParamPrimitiveSmooth1189
set_option pp.fullNames true in
#print KerRealSeamBLemma1Reduction1189.Fibre1172ii
set_option pp.fullNames true in
#print KWJoinObjects796.phi
set_option pp.fullNames true in
#print KWSequential713.primitive
set_option pp.fullNames true in
#print KWSequential713.liftHeight
set_option pp.fullNames true in
#print KWSequential713.PairSmooth
set_option pp.fullNames true in
#print KWA3SliceCore.spatialH
set_option pp.fullNames true in
#print KerRealSeamBPort1183.U5_stmt
#check @intervalIntegral.integral_add_adjacent_intervals
#check @MeasureTheory.contDiffOn_convolution_right_with_param
#check @intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
#print axioms KerRealSeamBLemma1Reduction1189.seamB_pairSmooth_of_section_of_param1189
#print axioms KerRealSeamBLemma1Reduction1189.phi_split1189
#print axioms KerRealSeamBLemma1Reduction1189Check.u5_stmt_of_param1189
#print axioms KerRealSeamBLemma1Reduction1189Check.nonvacuous_zero_contract1189
