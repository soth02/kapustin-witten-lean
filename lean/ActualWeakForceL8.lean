import ActualWeakForceLp
import A3EuclideanInteriorEntry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWActualWeakForceEight
open KWActualWeakForce
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EuclideanCoordinates
open KWA3ConstantPrincipalRows KWWeakClifford MeasureTheory Set
open KWA3EuclideanInteriorEntry KWA3EnergyCarrier KWA3PhysicalWeakField
open scoped ENNReal ContDiff

local instance holder16168 : ENNReal.HolderTriple 16 16 8 := ⟨by
  rw [show (16:ℝ≥0∞)=2*8 by norm_num,ENNReal.mul_inv,←add_mul,
    ENNReal.inv_two_add_inv_two,one_mul] <;> norm_num⟩

theorem actual_force_memLp_eight (B v : Correction) (mu : Measure Point) [IsFiniteMeasure mu]
    (hu : MemLp (fieldVector v) 16 mu)
    (hV : AEStronglyMeasurable (physicalCoefficient B) mu)
    (he : AEStronglyMeasurable (physicalForcing B) mu)
    (M T : ℝ)
    (hbound : ∀ᵐp ∂mu, ‖actualForce B v p‖≤
      quadraticC*‖fieldVector v p‖^2+M*‖fieldVector v p‖+T) :
    MemLp (actualForce B v) 8 mu := by
  have hs : AEStronglyMeasurable (fun p=>correctionValue v p) mu := by
    simpa only [Function.comp_def,fieldVector,coordinateState_euclideanState] using
      coordinateState.continuous.comp_aestronglyMeasurable hu.1
  have hvs := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hV.prodMk hs)
  have hq := (KWA2QuadraticAlgebra.bilinear.continuous.clm_apply continuous_id).comp_aestronglyMeasurable hs
  have hf : AEStronglyMeasurable (actualForce B v) mu := by
    exact (rowsMap.continuous.comp_aestronglyMeasurable ((hvs.add hq).add he)).neg
  have hsq : MemLp (fun p=>‖fieldVector v p‖^2) 8 mu := by
    simpa only [pow_two] using hu.norm.mul' hu.norm
  have hu8 : MemLp (fun p=>‖fieldVector v p‖) 8 mu :=
    hu.norm.mono_exponent (by norm_num)
  have hmajor : MemLp (fun p=>quadraticC*‖fieldVector v p‖^2+
      M*‖fieldVector v p‖+T) 8 mu :=
    ((hsq.const_mul quadraticC).add (hu8.const_mul M)).add (memLp_const T)
  exact hmajor.mono' hf hbound

/-- Local L8 integrability of the actual nonlinear force follows from the
already supplied local L16 field and smooth actual coefficients. -/
theorem compact_actual_force_memLp_eight (B v : Correction) (K : Set Point) (hK : IsCompact K)
    (hu : MemLp (fieldVector v) 16 (halfSpaceMeasure.restrict K))
    (hV : ContinuousOn (physicalCoefficient B) K)
    (he : ContinuousOn (physicalForcing B) K) :
    MemLp (actualForce B v) 8 (halfSpaceMeasure.restrict K) := by
  have hfinite : halfSpaceMeasure K<⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le halfSpace K) hK.measure_lt_top
  letI : IsFiniteMeasure (halfSpaceMeasure.restrict K) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  obtain ⟨M,T,_,_,hbound⟩ := compact_force_bound B K hK hV he
  apply actual_force_memLp_eight B v _ hu
    (hV.aestronglyMeasurable hK.measurableSet)
    (he.aestronglyMeasurable hK.measurableSet) M T
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact hbound v p hp

end KWActualWeakForceEight
