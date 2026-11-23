import KerRealOddFourRawSystem907
import KerRealE1SymbolBridge924

set_option autoImplicit false
noncomputable section
namespace KerRealOriginalPotentialSystem985
open KWSequential713 KWJoinObjects796 KWA3StaticSlices
open KWE3HExt146 KWTargetApproximation
open scoped Matrix

abbrev E985 := KerRealE1SymbolBridge924.E
noncomputable def u985 (d : Data) (z : SpatialPoint) : ℝ := U d (insertTime 0 z)
noncomputable def coeff985 (f : Field) (z : SpatialPoint) : E985 :=
  (WithLp.equiv 2 _).symm (fun k : Fin 4 => co 3 k.val f z)
noncomputable def potential985 (d : Data) (z : SpatialPoint) : E985 →L[ℝ] E985 :=
  (Matrix.toEuclideanLin
    (Matrix.diagonal (![-1,-1,1,1] : Fin 4 → ℝ) *
      KerRealE1SymbolBridge924.symbolMatrix
        (fun j => spatialCoordDeriv (u985 d) z j))).toContinuousLinearMap

/-- Inherited060 restriction at `U d`, time `0`: carrier-free re-export. -/
theorem gradient_insertTime985 (d : Data) (z : SpatialPoint) (j : Fin 3) :
    KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z) =
      spatialCoordDeriv (u985 d) z j :=
  (spatial_derivative_restrict (U d) 0 z j).symm

/-- The four rows of `diag(-1,-1,1,1) * symbolMatrix g`, `g` the spatial gradient. -/
theorem potential_apply985 (d : Data) (z : SpatialPoint) (v : E985) :
    potential985 d z v = (WithLp.equiv 2 _).symm ![
      -(spatialCoordDeriv (u985 d) z 0 * v 0 + spatialCoordDeriv (u985 d) z 1 * v 1 +
          spatialCoordDeriv (u985 d) z 2 * v 2),
      -(spatialCoordDeriv (u985 d) z 1 * v 0 - spatialCoordDeriv (u985 d) z 0 * v 1 -
          spatialCoordDeriv (u985 d) z 2 * v 3),
      spatialCoordDeriv (u985 d) z 2 * v 1 - spatialCoordDeriv (u985 d) z 1 * v 2 -
          spatialCoordDeriv (u985 d) z 0 * v 3,
      spatialCoordDeriv (u985 d) z 2 * v 0 - spatialCoordDeriv (u985 d) z 0 * v 2 +
          spatialCoordDeriv (u985 d) z 1 * v 3] := by
  ext k
  fin_cases k <;>
    simp [potential985, KerRealE1SymbolBridge924.symbolMatrix, Matrix.toEuclideanLin_apply,
      KerRealE1Clifford922.A, KerRealE1Clifford922.Ax, KerRealE1Clifford922.Aw,
      KerRealE1Clifford922.Ay, Matrix.mulVec, dotProduct, Matrix.diagonal_mul,
      Fin.sum_univ_succ] <;> ring

theorem coeff_apply0 (f : Field) (z : SpatialPoint) : coeff985 f z 0 = co 3 0 f z := rfl
theorem coeff_apply1 (f : Field) (z : SpatialPoint) : coeff985 f z 1 = co 3 1 f z := rfl
theorem coeff_apply2 (f : Field) (z : SpatialPoint) : coeff985 f z 2 = co 3 2 f z := rfl
theorem coeff_apply3 (f : Field) (z : SpatialPoint) : coeff985 f z 3 = co 3 3 f z := rfl

/-- The924 and060 coordinate derivatives are the same totalized expression. -/
theorem coordDeriv_eq_spatial985 (b : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv b z j = spatialCoordDeriv b z j := rfl

theorem residuals_eq_system985 (d : Data) (f : Field) (z : SpatialPoint) :
    (WithLp.equiv 2 _).symm (KerRealOddFourRawSystem907.residuals d f z) =
      KerRealE1SymbolBridge924.principal (coeff985 f) z +
        potential985 d z (coeff985 f z) := by
  rw [potential_apply985]
  ext k
  fin_cases k <;>
    simp [KerRealOddFourRawSystem907.residuals, KerRealE1SymbolBridge924.principal,
      gradient_insertTime985, coeff_apply0, coeff_apply1, coeff_apply2, coeff_apply3,
      coordDeriv_eq_spatial985] <;> ring

theorem hpt_zero_iff_system985 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z = 0 ↔
      KerRealE1SymbolBridge924.principal (coeff985 f) z +
        potential985 d z (coeff985 f z) = 0 := by
  rw [KerRealOddFourRawSystem907.hpt_eq_zero_iff_residuals, ← residuals_eq_system985]
  constructor
  · intro h
    ext k
    simpa using h k
  · intro h k
    simpa using congrArg (fun w : E985 => w k) h

end KerRealOriginalPotentialSystem985
