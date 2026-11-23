import KerRealOriginalPotentialSystem985
import KerRealScalarHeightGradient919
import QuarterGeometry988
import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option autoImplicit false
noncomputable section
namespace KerRealScaledPotential997
open KWA3StaticSlices
open MeasureTheory

/-- The matrix-to-operator map in the body of `potential985`, at an arbitrary gradient vector. -/
noncomputable def gradPotential997 (g : Fin 3 → ℝ) :
    KerRealOriginalPotentialSystem985.E985 →L[ℝ] KerRealOriginalPotentialSystem985.E985 :=
  (Matrix.toEuclideanLin
    (Matrix.diagonal (![-1,-1,1,1] : Fin 4 → ℝ) *
      KerRealE1SymbolBridge924.symbolMatrix g)).toContinuousLinearMap

/-- Source-body identification: `u985` and `scalarOnSlice` are both `U d (insertTime 0 ·)`. -/
theorem u985_eq_scalarOnSlice997 (d : KWTargetApproximation.Data) :
    KerRealOriginalPotentialSystem985.u985 d =
      KerRealScalarLocalLaplacian912.scalarOnSlice d := rfl

/-- `potential985` is `gradPotential997` of the actual totalized coordinate gradient. -/
theorem potential985_eq_grad997 (d : KWTargetApproximation.Data) (w : SpatialPoint) :
    KerRealOriginalPotentialSystem985.potential985 d w =
      gradPotential997 (fun j => spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) w j) :=
  rfl

/-- Guard 3 (ii): the gradient-to-potential map is continuous (linear in finite dimension). -/
theorem continuous_gradPotential997 : Continuous gradPotential997 := by
  have hsym : Continuous KerRealE1SymbolBridge924.symbolMatrix := by
    unfold KerRealE1SymbolBridge924.symbolMatrix
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have hmat : Continuous fun g : Fin 3 → ℝ =>
      Matrix.diagonal (![-1,-1,1,1] : Fin 4 → ℝ) * KerRealE1SymbolBridge924.symbolMatrix g :=
    continuous_const.matrix_mul hsym
  let L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ]
      (KerRealOriginalPotentialSystem985.E985 →L[ℝ] KerRealOriginalPotentialSystem985.E985) :=
    (LinearMap.toContinuousLinearMap.toLinearMap).comp
      (Matrix.toEuclideanLin (m := Fin 4) (n := Fin 4) (𝕜 := ℝ)).toLinearMap
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  exact hL.comp hmat

/-- Guard 3 (i): the actual coordinate derivatives of `u985` are continuous on the open
half-height ball. -/
theorem coordDeriv_continuousOn997 (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarData d) (c : SpatialPoint) (hc : 0 < c 2) (j : Fin 3) :
    ContinuousOn
      (fun w => spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) w j)
      (KerRealP7InteriorGradient915.ball908 c (c 2 / 2)) := by
  have hsm := KerRealScalarHeightGradient919.scalar_smooth_ball d hs c hc
  have hopen := KerRealP7InteriorGradient915.isOpen_ball908 c (c 2 / 2)
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hfd := hsm.continuousOn_fderiv_of_isOpen hopen h1
  have happ : ContinuousOn
      (fun w => fderiv ℝ (KerRealScalarLocalLaplacian912.scalarOnSlice d) w (Pi.single j 1))
      (KerRealP7InteriorGradient915.ball908 c (c 2 / 2)) :=
    hfd.clm_apply continuousOn_const
  refine happ.congr fun w hw => ?_
  have hdiff : DifferentiableAt ℝ (KerRealScalarLocalLaplacian912.scalarOnSlice d) w :=
    (hsm.differentiableOn h1).differentiableAt (hopen.mem_nhds hw)
  exact KerRealP7InteriorGradient915.spatialCoordDeriv_fderiv hdiff j

/-- The quarter ball around `c` lies in the half-height ball around `c`. -/
theorem quarter_subset_half997 (c : SpatialPoint) (hc : 0 < c 2) :
    KerRealP7InteriorGradient915.ball908 c (c 2 / 4) ⊆
      KerRealP7InteriorGradient915.ball908 c (c 2 / 2) := by
  rintro z ⟨-, hz⟩
  refine ⟨by positivity, lt_trans hz ?_⟩
  nlinarith

theorem scaled_potential_continuous997
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (c : SpatialPoint) (hc : 0 < c 2) :
    ContinuousOn
      (fun q : SpatialPoint => (c 2 / 4) •
        KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q))
      (KerRealP7InteriorGradient915.ball908 0 1) := by
  have hA : Continuous fun q : SpatialPoint => c + (c 2 / 4) • q :=
    continuous_const.add (continuous_const.smul continuous_id)
  have hmaps : Set.MapsTo (fun q : SpatialPoint => c + (c 2 / 4) • q)
      (KerRealP7InteriorGradient915.ball908 0 1)
      (KerRealP7InteriorGradient915.ball908 c (c 2 / 2)) := by
    intro q hq
    apply quarter_subset_half997 c hc
    rw [← KerRealQuarterHeightGeometry988.quarter_ball_image988 c hc]
    exact Set.mem_image_of_mem _ hq
  have hvec : ContinuousOn
      (fun q : SpatialPoint => fun j : Fin 3 =>
        spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) (c + (c 2 / 4) • q) j)
      (KerRealP7InteriorGradient915.ball908 0 1) :=
    continuousOn_pi.mpr fun j =>
      (coordDeriv_continuousOn997 d hs c hc j).comp hA.continuousOn hmaps
  exact continuousOn_const.smul (continuous_gradPotential997.comp_continuousOn hvec)

theorem scaled_potential_aestronglyMeasurable997
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (c : SpatialPoint) (hc : 0 < c 2) :
    AEStronglyMeasurable
      (fun q : SpatialPoint => (c 2 / 4) •
        KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q))
      ((volume : Measure SpatialPoint).restrict
        (KerRealP7InteriorGradient915.ball908 0 1)) :=
  (scaled_potential_continuous997 d hs c hc).aestronglyMeasurable
    (KerRealP7InteriorGradient915.isOpen_ball908 0 1).measurableSet

end KerRealScaledPotential997
