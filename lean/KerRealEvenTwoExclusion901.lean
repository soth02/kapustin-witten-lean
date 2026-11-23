import KerRealEvenTwoTransport899
set_option autoImplicit false
noncomputable section
namespace KerRealEvenTwoExclusion901
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open KerRealProjectionAlgebra800 KerRealTypeIINormSplit804 KerRealEvenTwoRows899
open scoped ContDiff ENNReal Topology RealInnerProductSpace

noncomputable def pairLinear : FieldValue →ₗ[ℝ] PairValue where
  toFun x := pair (co 1 0 (fun _ => x) 0) (co 1 1 (fun _ => x) 0)
  map_add' x y := by
    ext k
    fin_cases k <;> simp [pair, co, inner_add_left]
  map_smul' c x := by
    ext k
    fin_cases k <;> simp [pair, co, inner_smul_left, PiLp.smul_apply]

noncomputable def pairCLM : FieldValue →L[ℝ] PairValue := pairLinear.toContinuousLinearMap

theorem pairCLM_apply (x : FieldValue) :
    pairCLM x = pair ((Real.sqrt 2)⁻¹ * (x (1,1,1) - x (1,2,2)))
      ((Real.sqrt 2)⁻¹ * (x (1,1,2) + x (1,2,1))) := by
  change pair (co 1 0 (fun _ => x) 0) (co 1 1 (fun _ => x) 0) = _
  rw [co0, co1]

theorem pairCLM_proj (f : Field) (z : SpatialPoint) :
    pairCLM (proj 1 f z) = pair (co 1 0 f z) (co 1 1 f z) := by
  rw [pairCLM_apply, co0, co1]
  congr 1 <;> simp [proj, projValue_rawP, rawP] <;> ring

theorem proj_reconstruct (f : Field) (z : SpatialPoint) :
    proj 1 f z = co 1 0 f z • rt (b 1 1) (-b 2 2) +
      co 1 1 f z • rt (b 1 2) (b 2 1) := by
  simp [proj, projValue, sectorBasis, co]

theorem pair_zero_proj_zero (f : Field) (z : SpatialPoint)
    (h : pair (co 1 0 f z) (co 1 1 f z) = 0) : proj 1 f z = 0 := by
  have h0 := congrArg (fun v : PairValue => v 0) h
  have h1 := congrArg (fun v : PairValue => v 1) h
  change co 1 0 f z = 0 at h0
  change co 1 1 f z = 0 at h1
  rw [proj_reconstruct, h0, h1, zero_smul, zero_smul, add_zero]

theorem pair_hardy (f : Field)
    (hH : MemLp (fun z => (z 2)⁻¹ • proj 1 f z) 2 spatialMeasure) :
    MemLp (heightDivide 1 (fun z => pair (co 1 0 f z) (co 1 1 f z))) 2 spatialMeasure := by
  have hh := pairCLM.comp_memLp' hH
  unfold KWSequential713.heightDivide
  simpa only [pow_one, Function.comp_def, map_smul, pairCLM_proj] using hh

theorem pair_norm_sq (x y : ℝ) : ‖pair x y‖ ^ 2 = x^2 + y^2 := by
  simp [PiLp.norm_sq_eq_of_L2, pair, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

theorem proj_norm_sq (f : Field) (z : SpatialPoint) :
    ‖proj 1 f z‖ ^ 2 =
      ((f z (1,1,1) - f z (1,2,2))^2 +
       (f z (1,1,2) + f z (1,2,1))^2) / 2 := by
  simp [PiLp.norm_sq_eq_of_L2, proj, projValue_rawP, rawP,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  <;> ring

theorem pair_proj_norm (f : Field) (z : SpatialPoint) :
    ‖pair (co 1 0 f z) (co 1 1 f z)‖ = ‖proj 1 f z‖ := by
  have hs : ‖pair (co 1 0 f z) (co 1 1 f z)‖ ^ 2 = ‖proj 1 f z‖ ^ 2 := by
    rw [pair_norm_sq, proj_norm_sq, co0, co1]
    ring_nf
    rw [invroot_sq]
    ring
  nlinarith [norm_nonneg (pair (co 1 0 f z) (co 1 1 f z)), norm_nonneg (proj 1 f z)]

theorem even2_zero796
    (hv : VerticalExclusion) (d : Data) (M : ℝ) (hW : WeightBound d.a M (weight d))
    (f : Field) (hH : MemLp ((fun z => (z 2)⁻¹ • proj 1 f z)) 2 spatialMeasure)
    (c : (Fin 2 → ℝ) → PairValue)
    (htr : ∀ᵐ z ∂spatialMeasure,
      pair (co 1 0 f z) (co 1 1 f z) = weight d z • c ![z 0,z 1]) :
    proj 1 f =ᵐ[spatialMeasure] 0 := by
  have hz := hv d.a M (weight d) hW _ c (pair_hardy f hH) htr
  filter_upwards [hz] with z hz
  exact pair_zero_proj_zero f z hz
end KerRealEvenTwoExclusion901
