import ActualWeakForce
import A3EuclideanInteriorEntry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWActualWeakForce
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EuclideanCoordinates
open KWA3ConstantPrincipalRows KWWeakClifford MeasureTheory Set
open KWA3EuclideanInteriorEntry KWA3EnergyCarrier KWA3PhysicalWeakField
open scoped ENNReal ContDiff

local instance holder442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_inv,←add_mul,
    ENNReal.inv_two_add_inv_two,one_mul] <;> norm_num⟩

theorem actual_force_memLp (B v : Correction) (mu : Measure Point) [IsFiniteMeasure mu]
    (hu : MemLp (fieldVector v) 4 mu)
    (hV : AEStronglyMeasurable (physicalCoefficient B) mu)
    (he : AEStronglyMeasurable (physicalForcing B) mu)
    (M T : ℝ)
    (hbound : ∀ᵐp ∂mu, ‖actualForce B v p‖≤
      quadraticC*‖fieldVector v p‖^2+M*‖fieldVector v p‖+T) :
    MemLp (actualForce B v) 2 mu := by
  have hs : AEStronglyMeasurable (fun p=>correctionValue v p) mu := by
    simpa only [Function.comp_def,fieldVector,coordinateState_euclideanState] using
      coordinateState.continuous.comp_aestronglyMeasurable hu.1
  have hvs := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hV.prodMk hs)
  have hq := (KWA2QuadraticAlgebra.bilinear.continuous.clm_apply continuous_id).comp_aestronglyMeasurable hs
  have hf : AEStronglyMeasurable (actualForce B v) mu := by
    exact (rowsMap.continuous.comp_aestronglyMeasurable ((hvs.add hq).add he)).neg
  have hsq : MemLp (fun p=>‖fieldVector v p‖^2) 2 mu := by
    simpa only [pow_two] using hu.norm.mul' hu.norm
  have hu2 : MemLp (fun p=>‖fieldVector v p‖) 2 mu :=
    hu.norm.mono_exponent (by norm_num)
  have hmajor : MemLp (fun p=>quadraticC*‖fieldVector v p‖^2+
      M*‖fieldVector v p‖+T) 2 mu :=
    ((hsq.const_mul quadraticC).add (hu2.const_mul M)).add (memLp_const T)
  exact hmajor.mono' hf hbound

/-- Local square integrability of the actual nonlinear force follows from the
already supplied local L4 field and smooth actual coefficients. -/
theorem compact_actual_force_memLp (B v : Correction) (K : Set Point) (hK : IsCompact K)
    (hu : MemLp (fieldVector v) 4 (halfSpaceMeasure.restrict K))
    (hV : ContinuousOn (physicalCoefficient B) K)
    (he : ContinuousOn (physicalForcing B) K) :
    MemLp (actualForce B v) 2 (halfSpaceMeasure.restrict K) := by
  have hfinite : halfSpaceMeasure K<⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le halfSpace K) hK.measure_lt_top
  letI : IsFiniteMeasure (halfSpaceMeasure.restrict K) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  obtain ⟨M,T,_,_,hbound⟩ := compact_force_bound B K hK hV he
  apply actual_force_memLp B v _ hu
    (hV.aestronglyMeasurable hK.measurableSet)
    (he.aestronglyMeasurable hK.measurableSet) M T
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact hbound v p hp

theorem entry_force_memLp (d : KWTargetApproximation.Data)
    (s : KWTargetApproximation.Amplitude) (nu : ℝ) (hnu : 0≤nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (K : Set Point) (hK : IsCompact K) (hKH : K⊆halfSpace) :
    MemLp (actualForce (KWTargetApproximation.approximation d s)
      (physicalField d s nu X)) 2 (halfSpaceMeasure.restrict K) := by
  exact compact_actual_force_memLp _ _ K hK (he.2.2.1 K hK)
    (he.2.2.2.2.1.continuousOn.mono hKH)
    (he.2.2.2.2.2.1.continuousOn.mono hKH)

end KWActualWeakForce
