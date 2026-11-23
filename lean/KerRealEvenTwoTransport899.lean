import KerRealEvenTwoRows899
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
namespace KerRealEvenTwoTransport899
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open KerRealProjectionAlgebra800 KerRealEvenTwoRows899
open scoped ContDiff ENNReal Topology RealInnerProductSpace

theorem liftHeight_update (z : SpatialPoint) (s : ℝ) :
    liftHeight z s = Function.update z 2 s := by
  ext j
  fin_cases j <;> simp [liftHeight, Function.update_apply]

theorem liftHeight_self (z : SpatialPoint) : liftHeight z (z 2) = z := by
  rw [liftHeight_update, Function.update_eq_self]

theorem co_line (k : ℕ) (f : Field) (z : SpatialPoint)
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s => co 1 k f (liftHeight z s))
      (spatialCoordDeriv (co 1 k f) z 2) (z 2) := by
  rw [co_deriv k f z 2 hf]
  have hh := (innerSL ℝ ((sectorBasis 1)[k]?.getD 0)).hasFDerivAt.comp_hasDerivAt
    (z 2) (line_differentiable f z 2 hf).hasDerivAt
  simpa only [Function.comp_def, co, firstJet, innerSL_apply, real_inner_comm,
    liftHeight_update] using hh

theorem U_line (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    HasDerivAt (fun s => U d (insertTime 0 (liftHeight z s)))
      (KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)) (z 2) := by
  have ho : IsOpen KWMinimumTarget.scalarHalfSpace :=
    isOpen_lt continuous_const (continuous_snd.snd)
  have hp : (z 0, z 1, z 2) ∈ KWMinimumTarget.scalarHalfSpace := hz
  have hd : DifferentiableAt ℝ d.scalar (z 0, z 1, z 2) :=
    (hs.1.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (fun s : ℝ => (z 0, z 1, s)) (z 2) :=
    (differentiableAt_const (z 0)).prodMk
      ((differentiableAt_const (z 1)).prodMk differentiableAt_id)
  have hh := (hd.comp (z 2) hl).hasDerivAt
  change HasDerivAt (fun s => d.scalar (z 0,z 1,s))
    (deriv (fun s => d.scalar (z 0,z 1,s)) (z 2)) (z 2)
  exact hh

/-- An elementary ODE lemma on the connected open positive ray; the anchor is 1. -/
theorem integrating_factor (u g : ℝ → ℝ) (du : ℝ → ℝ)
    (hu : ∀ y, 0 < y → HasDerivAt u (du y) y)
    (hg : ∀ y, 0 < y → HasDerivAt g (du y * g y) y) :
    ∀ y, 0 < y → g y = Real.exp (u y) * (Real.exp (-u 1) * g 1) := by
  have hh : ∀ y, 0 < y → HasDerivAt (fun t => Real.exp (-u t) * g t) 0 y := by
    intro y hy
    convert ((hu y hy).neg.exp.mul (hg y hy)) using 1 <;> ring
  intro y hy
  have hc := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hh t ht).deriv) hy (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  have he : Real.exp (u y) * Real.exp (-u y) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    g y = Real.exp (u y) * (Real.exp (-u y) * g y) := by rw [← mul_assoc, he, one_mul]
    _ = _ := congrArg (fun a : ℝ => Real.exp (u y) * a) hc

theorem even2_transport796
    (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 1 f)) z = 0) :
    ∃ c : (Fin 2 → ℝ) → PairValue, ∀ z ∈ spatialH,
      pair (co 1 0 f z) (co 1 1 f z) = weight d z • c ![z 0,z 1] := by
  refine ⟨fun q => Real.exp (-U d (insertTime 0 ![q 0,q 1,1])) •
    pair (co 1 0 f ![q 0,q 1,1]) (co 1 1 f ![q 0,q 1,1]), ?_⟩
  intro z hz
  have hcoeff : ∀ k : Fin 2, co 1 k.val f z = weight d z *
      (Real.exp (-U d (insertTime 0 (liftHeight z 1))) * co 1 k.val f (liftHeight z 1)) := by
    intro k
    have hU := fun y (hy : 0 < y) => U_line d hs (liftHeight z y)
      (by simpa [spatialH, liftHeight] using hy)
    have hG : ∀ y, 0 < y → HasDerivAt (fun s => co 1 k.val f (liftHeight z s))
        (KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 (liftHeight z y)) *
          co 1 k.val f (liftHeight z y)) y := by
      intro y hy
      have hzy : liftHeight z y ∈ spatialH := by simpa [spatialH, liftHeight] using hy
      have hdf : DifferentiableAt ℝ f (liftHeight z y) :=
        (hf.contDiffAt (openH.mem_nhds hzy)).differentiableAt (by simp)
      have hh := co_line k.val f (liftHeight z y) hdf
      rw [coefficient_equations d f (liftHeight z y) hdf (hker _ hzy) k] at hh
      simpa [liftHeight] using hh
    have hUU : ∀ y, 0 < y → HasDerivAt (fun s => U d (insertTime 0 (liftHeight z s)))
        (KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 (liftHeight z y))) y := by
      intro y hy
      simpa [liftHeight] using hU y hy
    simpa only [liftHeight_self, weight] using
      integrating_factor _ _ _ hUU hG (z 2) hz
  ext k
  fin_cases k
  · simpa [pair, weight, liftHeight, PiLp.smul_apply, smul_eq_mul] using hcoeff 0
  · simpa [pair, weight, liftHeight, PiLp.smul_apply, smul_eq_mul] using hcoeff 1

end KerRealEvenTwoTransport899
