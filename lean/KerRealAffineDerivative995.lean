import KerRealE1SymbolBridge924
import A3StaticSlices
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices
open scoped Matrix
namespace KerRealAffineDerivative995
abbrev Four908 := EuclideanSpace ℝ (Fin 4)
noncomputable def principal908 (F : SpatialPoint → Four908) (z : SpatialPoint) : Four908 :=
  (WithLp.equiv 2 _).symm ![
    spatialCoordDeriv (fun q => F q 0) z 0 + spatialCoordDeriv (fun q => F q 1) z 1 + spatialCoordDeriv (fun q => F q 2) z 2,
    spatialCoordDeriv (fun q => F q 0) z 1 - spatialCoordDeriv (fun q => F q 1) z 0 - spatialCoordDeriv (fun q => F q 3) z 2,
    spatialCoordDeriv (fun q => F q 1) z 2 - spatialCoordDeriv (fun q => F q 2) z 1 - spatialCoordDeriv (fun q => F q 3) z 0,
    spatialCoordDeriv (fun q => F q 0) z 2 - spatialCoordDeriv (fun q => F q 2) z 0 + spatialCoordDeriv (fun q => F q 3) z 1]

/-- The 908 principal body is definitionally the 924 body: `spatialCoordDeriv` and
`KerRealE1SymbolBridge924.coordDeriv` are the same totalized line derivative
`deriv (fun s => b (Function.update z j s)) (z j)` on `Fin 3 → ℝ`. -/
theorem principal_body995 (F : SpatialPoint → Four908) (z : SpatialPoint) :
    principal908 F z = KerRealE1SymbolBridge924.principal F z := by
  rfl

/-- accepted991 PROOF.md §2: the whole-line update identity, for every real `s`. -/
theorem affine_update995 (c z : SpatialPoint) (r s : ℝ) (j : Fin 3) :
    c + r • Function.update z j s =
      Function.update (c + r • z) j (c j + r * s) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [Function.update_self]
  · simp [Function.update_of_ne h]

/-- accepted991 Theorem A: `hasDerivAt_update` and differentiability at `c + r • z`
give the coordinate-line derivative of `b`; the real affine line `s ↦ c j + r * s`
then contributes the factor `r` by the chain rule. -/
theorem affine_scalar_derivative995 (c z : SpatialPoint) (r : ℝ) (hr : r ≠ 0)
    (b : SpatialPoint → ℝ) (j : Fin 3)
    (hb : DifferentiableAt ℝ b (c + r • z)) :
    spatialCoordDeriv (fun q => b (c + r • q)) z j =
      r * spatialCoordDeriv b (c + r • z) j := by
  set x : SpatialPoint := c + r • z with hx
  have hxj : x j = c j + r * z j := by simp [hx]
  -- the coordinate line of `b` through `x` along axis `j`
  have hline : HasDerivAt (fun t => b (Function.update x j t))
      (fderiv ℝ b x (Pi.single j (1 : ℝ))) (x j) := by
    have hb' : HasFDerivAt b (fderiv ℝ b x) (Function.update x j (x j)) := by
      rw [Function.update_eq_self]
      exact hb.hasFDerivAt
    exact hb'.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))
  have hcoord : spatialCoordDeriv b x j = fderiv ℝ b x (Pi.single j (1 : ℝ)) :=
    hline.deriv
  -- the real affine inner map
  have hinner : HasDerivAt (fun s : ℝ => c j + r * s) r (z j) := by
    simpa using ((hasDerivAt_id (z j)).const_mul r).const_add (c j)
  have hline' : HasDerivAt (fun t => b (Function.update x j t))
      (fderiv ℝ b x (Pi.single j (1 : ℝ))) (c j + r * z j) := by
    rw [← hxj]
    exact hline
  have hcomp : HasDerivAt (fun s => b (Function.update x j (c j + r * s)))
      (fderiv ℝ b x (Pi.single j (1 : ℝ)) * r) (z j) := by
    have h := hline'.comp (z j) hinner
    exact h
  have hfun : (fun s => b (c + r • Function.update z j s)) =
      fun s => b (Function.update x j (c j + r * s)) := by
    funext s
    rw [affine_update995]
  show deriv (fun s => b (c + r • Function.update z j s)) (z j) = r * spatialCoordDeriv b x j
  rw [hfun, hcomp.deriv, hcoord, mul_comm]

/-- accepted991 Theorem B: the same factor `r` from all twelve signed terms of
`principal908`, with HEADERS.txt:33–38's coordinate order, signs and WithLp lift. -/
theorem affine_principal995 (c z : SpatialPoint) (r : ℝ) (hr : r ≠ 0)
    (F : SpatialPoint → Four908)
    (hF : ∀ k : Fin 4, DifferentiableAt ℝ (fun p => F p k) (c + r • z)) :
    principal908 (fun q => F (c + r • q)) z =
      r • principal908 F (c + r • z) := by
  have h : ∀ (k : Fin 4) (j : Fin 3),
      spatialCoordDeriv (fun q => F (c + r • q) k) z j =
        r * spatialCoordDeriv (fun p => F p k) (c + r • z) j :=
    fun k j => affine_scalar_derivative995 c z r hr (fun p => F p k) j (hF k)
  simp only [principal908, h]
  rw [← WithLp.equiv_symm_smul]
  congr 1
  funext i
  fin_cases i <;> simp <;> ring
end KerRealAffineDerivative995
