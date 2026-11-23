import KerRealRadialSolve1027
import Mathlib.Analysis.Calculus.Deriv.Shift
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealReflectedLaplacian1063

theorem sub_update_eq_update_sub (x y : SpatialPoint) (j : Fin 3) (s : ℝ) :
    x - Function.update y j s = Function.update (x - y) j (x j - s) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Function.update_of_ne hij]

theorem coord_reflect_translate (K : SpatialPoint → ℝ) (x y : SpatialPoint) (j : Fin 3) :
    KWA3StaticSlices.spatialCoordDeriv (fun q => K (x - q)) y j =
      -KWA3StaticSlices.spatialCoordDeriv K (x - y) j := by
  unfold KWA3StaticSlices.spatialCoordDeriv
  have hslice : (fun s => K (x - Function.update y j s)) =
      fun s => (fun t => K (Function.update (x - y) j t)) (x j - s) := by
    funext s
    rw [sub_update_eq_update_sub]
  rw [hslice]
  exact deriv_comp_const_sub (fun t => K (Function.update (x - y) j t)) (x j) (y j)

theorem spatialCoordDeriv_neg (K : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3) :
    KWA3StaticSlices.spatialCoordDeriv (fun q => -K q) z j =
      -KWA3StaticSlices.spatialCoordDeriv K z j := by
  unfold KWA3StaticSlices.spatialCoordDeriv
  exact deriv.neg

theorem coord_reflect_translate_two (K : SpatialPoint → ℝ) (x y : SpatialPoint) (j : Fin 3) :
    KWA3StaticSlices.spatialCoordDeriv
      (fun q => KWA3StaticSlices.spatialCoordDeriv (fun q' => K (x - q')) q j) y j =
      KWA3StaticSlices.spatialCoordDeriv
        (fun q => KWA3StaticSlices.spatialCoordDeriv K q j) (x - y) j := by
  have h1 : (fun q => KWA3StaticSlices.spatialCoordDeriv (fun q' => K (x - q')) q j) =
      fun q => -KWA3StaticSlices.spatialCoordDeriv K (x - q) j := by
    funext q
    exact coord_reflect_translate K x q j
  rw [h1, spatialCoordDeriv_neg,
    coord_reflect_translate (fun q => KWA3StaticSlices.spatialCoordDeriv K q j) x y j, neg_neg]

theorem lap908_reflect_translate (K : SpatialPoint → ℝ) (x y : SpatialPoint) :
    KerRealWeakPoisson1019.lap908 (fun q => K (x - q)) y =
      KerRealWeakPoisson1019.lap908 K (x - y) := by
  unfold KerRealWeakPoisson1019.lap908
  simp only [coord_reflect_translate_two]

end KerRealReflectedLaplacian1063
