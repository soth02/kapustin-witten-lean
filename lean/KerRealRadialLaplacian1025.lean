import KerRealWeakPoisson1019

set_option autoImplicit false
open KWA3StaticSlices KerRealWeakPoisson1019

namespace KerRealRadialLaplacian1025

noncomputable def radialQ (z : SpatialPoint) : ℝ := ∑ j : Fin 3, z j ^ 2

/-- One coordinate slice of the Euclidean squared radius. -/
theorem radialQ_update (z : SpatialPoint) (j : Fin 3) (s : ℝ) :
    radialQ (Function.update z j s) = radialQ z - z j ^ 2 + s ^ 2 := by
  simp only [radialQ, Fin.sum_univ_three]
  fin_cases j <;> simp [Function.update_apply] <;> ring

/-- The slice `s ↦ radialQ (update z j s)` has derivative `2 s`. -/
theorem hasDerivAt_radialQ_update (z : SpatialPoint) (j : Fin 3) (s : ℝ) :
    HasDerivAt (fun t => radialQ (Function.update z j t)) (2 * s) s := by
  have h := (hasDerivAt_pow 2 s).const_add (radialQ z - z j ^ 2)
  have e : (fun t => radialQ (Function.update z j t)) =
      fun t => radialQ z - z j ^ 2 + t ^ 2 := funext fun t => radialQ_update z j t
  rw [e]
  convert h using 1
  norm_num

/-- First coordinate derivative of a radial profile, at every point. -/
theorem spatialCoordDeriv_radial (G : ℝ → ℝ) (hG : Differentiable ℝ G)
    (q : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv (fun q => G (radialQ q)) q j = 2 * q j * deriv G (radialQ q) := by
  have h := ((hG (radialQ q)).hasDerivAt).comp_of_eq (q j) (hasDerivAt_radialQ_update q j (q j))
    (by rw [Function.update_eq_self])
  unfold spatialCoordDeriv
  exact h.deriv.trans (by ring)

/-- Second coordinate derivative of a radial profile along the same axis. -/
theorem spatialCoordDeriv_radial_two (G : ℝ → ℝ) (hG : Differentiable ℝ G)
    (hG' : Differentiable ℝ (deriv G)) (z : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv (fun q => spatialCoordDeriv (fun q => G (radialQ q)) q j) z j =
      2 * deriv G (radialQ z) + 4 * z j ^ 2 * deriv (deriv G) (radialQ z) := by
  have e : (fun q => spatialCoordDeriv (fun q => G (radialQ q)) q j) =
      fun q => 2 * q j * deriv G (radialQ q) :=
    funext fun q => spatialCoordDeriv_radial G hG q j
  rw [e]
  unfold spatialCoordDeriv
  simp only [Function.update_self]
  have h1 := ((hG' (radialQ z)).hasDerivAt).comp_of_eq (z j) (hasDerivAt_radialQ_update z j (z j))
    (by rw [Function.update_eq_self])
  have h2 := ((hasDerivAt_id' (z j)).const_mul (2 : ℝ)).mul h1
  have e2 : radialQ (Function.update z j (z j)) = radialQ z := by
    rw [Function.update_eq_self]
  exact h2.deriv.trans (by simp only [Function.comp_apply, e2]; ring)

theorem lap908_radial (G : ℝ → ℝ) (hG : ContDiff ℝ 2 G) (z : SpatialPoint) :
    lap908 (fun q => G (radialQ q)) z =
      6 * deriv G (radialQ z) + 4 * radialQ z * deriv (deriv G) (radialQ z) := by
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hG2 : Differentiable ℝ (deriv G) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hG
    exact (contDiff_succ_iff_deriv.mp hG).2.2.differentiable le_rfl
  unfold lap908
  simp only [spatialCoordDeriv_radial_two G hG1 hG2]
  simp only [Fin.sum_univ_three, radialQ]
  ring

end KerRealRadialLaplacian1025
