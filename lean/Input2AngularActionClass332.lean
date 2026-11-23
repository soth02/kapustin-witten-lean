import Input2AngularFullRepresentative288
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace Input2AngularActionClass332

/-- The positive-height cap of the full unit sphere is open, hence measurable. -/
theorem measurableSet_pos_height :
    MeasurableSet {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} := by
  have hheight : Continuous (fun n : Sphere3 => (n : Euc3) (2 : Fin 3)) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  exact (isOpen_lt continuous_const hheight).measurableSet

/-- The actual restricted sphere measure is finite. -/
instance sigmaPlus_isFiniteMeasure :
    IsFiniteMeasure ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := inferInstance

theorem full_action_class
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (hK : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    let sigmaPlus : Measure Sphere3 := ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    let Lf : Euc3 → CValue := fun q =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ f q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))
    let V : Euc3 → CValue → CValue := fun q =>
      Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
        ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1)
    let B0f : Euc3 → CValue := fun q =>
      Lf q - Input2ActualRadialClifford268.radialGamma
        (fun j => q j) (V q (f q)) - f q
    let a : Sphere3 → CValue := fun n => B0f (n : Euc3)
    MemLp a 2 sigmaPlus ∧
      ∃! b : Lp CValue 2 sigmaPlus,
        (b : Sphere3 → CValue) =ᵐ[sigmaPlus] a := by
  intro sigmaPlus Lf V B0f a
  obtain ⟨H, hH, _hHsupp, hHeq⟩ :=
    Input2AngularFullRepresentative288.angular_full_action_representative f hf hK
  haveI : CompactSpace Sphere3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have hcont : Continuous (fun n : Sphere3 => H (n : Euc3)) :=
    hH.continuous.comp continuous_subtype_val
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hHmem : MemLp (fun n : Sphere3 => H (n : Euc3)) 2 sigmaPlus :=
    MemLp.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun n => hC n (Set.mem_univ n))
  have hae : (fun n : Sphere3 => H (n : Euc3)) =ᵐ[sigmaPlus] a := by
    filter_upwards [ae_restrict_mem measurableSet_pos_height] with n hn
    exact hHeq n hn
  have ha : MemLp a 2 sigmaPlus := hHmem.ae_eq hae
  refine ⟨ha, ha.toLp a, ha.coeFn_toLp, ?_⟩
  intro b hb
  exact Lp.ext (hb.trans ha.coeFn_toLp.symm)

end Input2AngularActionClass332
