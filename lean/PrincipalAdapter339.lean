import A3SliceMeasure
import KWL0RegT1Energy329
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Pi

set_option autoImplicit false
noncomputable section

namespace KWPrincipalEnergy339
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory Matrix
open scoped ContDiff

noncomputable def coord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] SpatialPoint :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

theorem coord_apply (y : EuclideanSpace ℝ (Fin 3)) :
    coord y = WithLp.equiv 2 SpatialPoint y := rfl

theorem coord_volume : MeasurePreserving coord volume volume :=
  PiLp.volume_preserving_equiv (Fin 3)

/-- The literal coordinate derivative, with the two domain norms kept distinct. -/
theorem coordinate_derivative (f : SpatialPoint → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (hf : DifferentiableAt ℝ f (coord y)) :
    fderiv ℝ (fun y' => f (coord y')) y (EuclideanSpace.single j 1) =
      spatialCoordDeriv f (coord y) j := by
  have hu := hasDerivAt_update (coord y) j ((coord y) j)
  have hd : HasFDerivAt f (fderiv ℝ f (coord y))
      (Function.update (coord y) j ((coord y) j)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  have hh := (hd.comp_hasDerivAt ((coord y) j) hu).deriv
  change (fderiv ℝ (f ∘ coord) y) (EuclideanSpace.single j 1) = _
  rw [fderiv_comp y hf coord.differentiableAt]
  simpa only [coord, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.fderiv, EuclideanSpace.single, spatialCoordDeriv]
    using hh.symm

/-- A scalar component of the actual correction has the smoothness needed by E2. -/
theorem actual_component_smooth (v : SliceCorrection) (hv : SliceCore v)
    (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => v.1 (coord y) i k) := by
  have h := ((contDiff_apply ℝ ℝ k).comp
    ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hv.1.fst)).comp coord.contDiff
  exact h.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)

theorem spatial_clifford (i j : Fin 3) :
    (KWPrincipalSymbol.symbol i.succ)ᵀ * KWPrincipalSymbol.symbol j.succ +
      (KWPrincipalSymbol.symbol j.succ)ᵀ * KWPrincipalSymbol.symbol i.succ =
      if i = j then (2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0 := by
  simpa only [Fin.succ_inj] using KWPrincipalSymbol.transpose_clifford i.succ j.succ

end KWPrincipalEnergy339
