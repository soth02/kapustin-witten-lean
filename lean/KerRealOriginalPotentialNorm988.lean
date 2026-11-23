import KerRealOriginalPotentialSystem985
set_option autoImplicit false
noncomputable section
namespace KerRealOriginalPotentialNorm988
open KWA3StaticSlices KWTargetApproximation
open scoped BigOperators

/-- The fixed sign diagonal `diag(-1,-1,1,1)` of `potential985`, as a Euclidean map,
preserves the Euclidean `Fin 4` norm (coordinatewise squares). -/
theorem signDiag_norm988 (w : KerRealOriginalPotentialSystem985.E985) :
    ‖Matrix.toEuclideanLin (Matrix.diagonal (![-1,-1,1,1] : Fin 4 → ℝ)) w‖ = ‖w‖ := by
  have h : ‖Matrix.toEuclideanLin (Matrix.diagonal (![-1,-1,1,1] : Fin 4 → ℝ)) w‖ ^ 2 =
      ‖w‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_succ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Identical-carrier factorization: the985 potential is the sign diagonal applied to
the924 symbol at the literal spatial gradient of `u985 d` at `z`. -/
theorem potential_eq_signDiag_symbol988 (d : Data) (z : SpatialPoint)
    (v : KerRealOriginalPotentialSystem985.E985) :
    KerRealOriginalPotentialSystem985.potential985 d z v =
      Matrix.toEuclideanLin (Matrix.diagonal (![-1,-1,1,1] : Fin 4 → ℝ))
        (KerRealE1SymbolBridge924.symbol
          (fun j => spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) z j) v) := by
  simp only [KerRealOriginalPotentialSystem985.potential985, KerRealE1SymbolBridge924.symbol,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
    Equiv.apply_symm_apply, Matrix.mulVec_mulVec]

/-- No division by the gradient or vector norm; valid on both zero faces. -/
theorem potential_norm_vector988 (d : Data) (z : SpatialPoint)
    (v : KerRealOriginalPotentialSystem985.E985) :
    ‖KerRealOriginalPotentialSystem985.potential985 d z v‖ =
      Real.sqrt (∑ j : Fin 3,
        (spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) z j)^2) * ‖v‖ := by
  rw [potential_eq_signDiag_symbol988, signDiag_norm988]
  exact KerRealE1SymbolBridge924.symbol_norm _ v

theorem potential_opNorm_le988 (d : Data) (z : SpatialPoint) :
    ‖KerRealOriginalPotentialSystem985.potential985 d z‖ ≤
      Real.sqrt (∑ j : Fin 3,
        (spatialCoordDeriv (KerRealOriginalPotentialSystem985.u985 d) z j)^2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (fun v => le_of_eq (potential_norm_vector988 d z v))

end KerRealOriginalPotentialNorm988
