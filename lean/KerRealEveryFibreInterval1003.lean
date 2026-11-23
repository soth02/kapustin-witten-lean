import KerRealWeightedCompactDomination1002
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealEveryFibreInterval1003
abbrev Four908 := KerRealWeightedCompactDomination1002.Four908
noncomputable abbrev coeff908 := KerRealWeightedCompactDomination1002.coeff908
noncomputable abbrev hardy908 := KerRealWeightedCompactDomination1002.hardy908
noncomputable abbrev loIntegrand908 := KerRealWeightedCompactDomination1002.loIntegrand908

/-- The aliased lower integrand is literally `weight d z • pair (co 3 2 f z) (-co 3 3 f z)`. -/
theorem lo_eq1003 (d : Data) (f : Field) (z : SpatialPoint) :
    loIntegrand908 d f z = weight d z • pair (co 3 2 f z) (-co 3 3 f z) := rfl

/-- The weight is `exp` of the scalar at the spatial coordinates `(z 0, z 1, z 2)`. -/
theorem weight_eq1003 (d : Data) (z : SpatialPoint) :
    weight d z = Real.exp (d.scalar (z 0, z 1, z 2)) := rfl

/-- `ScalarData` (its smoothness clause) makes the weight continuous on the open half-space. -/
theorem weight_continuousOn1003 (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ContinuousOn (weight d) spatialH := by
  have hsm : ContDiffOn ℝ (∞ : WithTop ℕ∞) d.scalar KWMinimumTarget.scalarHalfSpace := hs.1
  have hc : Continuous (fun z : SpatialPoint => (z 0, z 1, z 2)) := by fun_prop
  have hmap : ContinuousOn (fun z : SpatialPoint => d.scalar (z 0, z 1, z 2)) spatialH :=
    hsm.continuousOn.comp hc.continuousOn (fun z hz => hz)
  have e : weight d = fun z => Real.exp (d.scalar (z 0, z 1, z 2)) := funext (weight_eq1003 d)
  rw [e]
  exact Real.continuous_exp.comp_continuousOn hmap

/-- The two-component Euclidean pair is jointly continuous. -/
theorem pair_continuous1003 : Continuous (fun p : ℝ × ℝ => pair p.1 p.2) := by
  show Continuous (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2])
  exact (PiLp.continuous_equiv_symm (p := 2) (β := fun _ : Fin 2 => ℝ)).comp
    (continuous_fst.matrixVecCons (continuous_snd.matrixVecCons continuous_const))

/-- Each original sector coefficient is continuous wherever the field is. -/
theorem co_continuousOn1003 (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (s : Fin 5) (k : ℕ) : ContinuousOn (co s k f) spatialH := by
  show ContinuousOn (fun z => @inner ℝ FieldValue _ (f z) ((sectorBasis s)[k]?.getD 0)) spatialH
  exact hf.continuousOn.inner continuousOn_const

/-- The actual lower integrand is continuous on the open half-space. -/
theorem lo_continuousOn1003 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContinuousOn (loIntegrand908 d f) spatialH := by
  have hp : ContinuousOn (fun z => pair (co 3 2 f z) (-co 3 3 f z)) spatialH :=
    pair_continuous1003.comp_continuousOn
      ((co_continuousOn1003 f hf 3 2).prodMk (co_continuousOn1003 f hf 3 3).neg)
  have e : loIntegrand908 d f = fun z => weight d z • pair (co 3 2 f z) (-co 3 3 f z) :=
    funext (lo_eq1003 d f)
  rw [e]
  exact (weight_continuousOn1003 d hs).smul hp

/-- The horizontal fibre map `s ↦ ![q 0, q 1, s]` is continuous. -/
theorem fibre_continuous1003 (q : Fin 2 → ℝ) :
    Continuous (fun s : ℝ => (![q 0, q 1, s] : SpatialPoint)) :=
  continuous_const.matrixVecCons (continuous_const.matrixVecCons
    (continuous_id.matrixVecCons continuous_const))

/-- Positive heights of a fibre lie in the open half-space. -/
theorem fibre_mapsTo1003 (q : Fin 2 → ℝ) (y : ℝ) :
    MapsTo (fun s : ℝ => (![q 0, q 1, s] : SpatialPoint)) (Ioc 0 y) spatialH :=
  fun s hs => (show 0 < ![q 0, q 1, s] 2 from hs.1)

theorem all_fibre_interval908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    ∀ q : (Fin 2 → ℝ), ∀ y : ℝ, 0 < y →
      IntervalIntegrable (fun s => loIntegrand908 d f ![q 0,q 1,s]) volume 0 y := by
  intro q y hy
  obtain ⟨C, -, hdom⟩ := KerRealWeightedCompactDomination1002.weighted_compact_domination908
    d hs {q} isCompact_singleton y hy
  have hcont : ContinuousOn (fun s => loIntegrand908 d f ![q 0,q 1,s]) (Ioc 0 y) :=
    (lo_continuousOn1003 d hs f hf).comp (fibre_continuous1003 q).continuousOn
      (fibre_mapsTo1003 q y)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le]
  refine MeasureTheory.Integrable.mono'
    ((continuous_const.mul Real.continuous_sqrt).integrableOn_Ioc
      (f := fun s => C * hardy908 f * Real.sqrt s))
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
  intro s hs'
  exact (hdom f hf hE hker q (Set.mem_singleton q) s hs'.1 hs'.2).1

end KerRealEveryFibreInterval1003
