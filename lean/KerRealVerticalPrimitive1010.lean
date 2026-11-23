import KerRealEveryFibreInterval1003
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealVerticalPrimitive1010
noncomputable abbrev loIntegrand908 := KerRealEveryFibreInterval1003.loIntegrand908

/-- Updating the vertical coordinate `2 : Fin 3` of `z` to `s` is literally `liftHeight z s`. -/
theorem update_two_eq_liftHeight1010 (z : SpatialPoint) (s : ℝ) :
    Function.update z 2 s = liftHeight z s := by
  ext i
  fin_cases i <;> rfl

/-- Evaluating `liftHeight z` at its own vertical coordinate `z 2` returns `z`. -/
theorem liftHeight_self1010 (z : SpatialPoint) :
    liftHeight z (z 2) = z := by
  rw [← update_two_eq_liftHeight1010, Function.update_eq_self]

/-- Evaluating `psi d f` along the vertical line `liftHeight z t` is the interval integral of
`loIntegrand908 d f (liftHeight z s)` on `0..t`. -/
theorem psi_liftHeight_eq1010 (d : Data) (f : Field) (z : SpatialPoint) (t : ℝ) :
    psi d f (liftHeight z t) = ∫ s in (0 : ℝ)..t, loIntegrand908 d f (liftHeight z s) :=
  rfl

/-- Every-fibre interval integrability of the vertical slice `s ↦ loIntegrand908 d f (liftHeight z s)`
on `0..z 2` at any `z ∈ spatialH`, from `KerRealEveryFibreInterval1003.all_fibre_interval908`. -/
theorem fibre_interval1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    IntervalIntegrable (fun s => loIntegrand908 d f (liftHeight z s)) volume 0 (z 2) :=
  KerRealEveryFibreInterval1003.all_fibre_interval908 d hs f hf hE hker ![z 0, z 1] (z 2) hz

/-- Continuity of the vertical fibre integrand on the positive ray `Ioi 0`. -/
theorem fibre_continuousOn_Ioi1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (z : SpatialPoint) :
    ContinuousOn (fun s => loIntegrand908 d f (liftHeight z s)) (Ioi 0) :=
  (KerRealEveryFibreInterval1003.lo_continuousOn1003 d hs f hf).comp
    (KerRealEveryFibreInterval1003.fibre_continuous1003 ![z 0, z 1]).continuousOn
    (fun s (hs0 : 0 < s) => (show 0 < liftHeight z s 2 from hs0))

/-- Local strong measurability at `𝓝 (z 2)` for `z ∈ spatialH`. -/
theorem fibre_stronglyMeasurableAtFilter1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    StronglyMeasurableAtFilter (fun s => loIntegrand908 d f (liftHeight z s)) (𝓝 (z 2)) :=
  ⟨Ioi 0, isOpen_Ioi.mem_nhds hz,
    (fibre_continuousOn_Ioi1010 d hs f hf z).aestronglyMeasurable measurableSet_Ioi⟩

/-- Continuity at the positive upper endpoint `z 2` for `z ∈ spatialH`. -/
theorem fibre_continuousAt1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    ContinuousAt (fun s => loIntegrand908 d f (liftHeight z s)) (z 2) :=
  (fibre_continuousOn_Ioi1010 d hs f hf z).continuousAt (isOpen_Ioi.mem_nhds hz)

/-- Right-endpoint FTC for the `PairValue`-valued lower primitive along the vertical fibre through
`z ∈ spatialH`. -/
theorem psi_liftHeight_hasDerivAt1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    HasDerivAt (fun t => psi d f (liftHeight z t))
      (weight d z • pair (co 3 2 f z) (-co 3 3 f z)) (z 2) := by
  have hftc : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, loIntegrand908 d f (liftHeight z s))
      (loIntegrand908 d f (liftHeight z (z 2))) (z 2) :=
    intervalIntegral.integral_hasDerivAt_right
      (fibre_interval1010 d hs f hf hE hker z hz)
      (fibre_stronglyMeasurableAtFilter1010 d hs f hf z hz)
      (fibre_continuousAt1010 d hs f hf z hz)
  rw [liftHeight_self1010 z] at hftc
  exact hftc

/-- Transporting a `PairValue`-valued vertical `HasDerivAt` along `liftHeight z` to the literal
coordinate-wise `pairDerivative F 2 z`. -/
theorem pairDerivative_of_hasDerivAt_liftHeight1010 (F : SpatialPoint → PairValue)
    (z : SpatialPoint) (v : PairValue)
    (h : HasDerivAt (fun t => F (liftHeight z t)) v (z 2)) :
    pairDerivative F 2 z = v := by
  ext k
  have hupd : (fun t => F (Function.update z 2 t) k) = (fun t => F (liftHeight z t) k) := by
    funext t
    rw [update_two_eq_liftHeight1010]
  have hk : HasDerivAt (fun t => F (Function.update z 2 t) k) (v k) (z 2) := by
    rw [hupd]
    exact (EuclideanSpace.proj k : PairValue →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (z 2) h
  exact hk.deriv

theorem vertical_ftc908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    ∀ z ∈ spatialH, pairDerivative (psi d f) 2 z =
      weight d z • pair (co 3 2 f z) (-co 3 3 f z) := by
  intro z hz
  exact pairDerivative_of_hasDerivAt_liftHeight1010 (psi d f) z
    (weight d z • pair (co 3 2 f z) (-co 3 3 f z))
    (psi_liftHeight_hasDerivAt1010 d hs f hf hE hker z hz)
end KerRealVerticalPrimitive1010
