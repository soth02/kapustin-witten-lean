import KerRealNestedPotentialHelpers880
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWOperatorConjugation KWPrincipalSymbol
open KerRealFirstOrderDictionary870
open scoped ContDiff Topology
namespace KerRealNestedOperatorCompletion880

theorem principal_differentiable (v : SpatialPoint → RV) (i : Fin 3)
    (z : SpatialPoint) (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z)
    (r : Fin 8) (k : Fin 3) :
    DifferentiableAt ℝ (fun q => principal i (v q) r k) z := by
  fin_cases i <;> fin_cases r <;> simp only [principal_formula,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.neg_apply]
  all_goals first | exact hv _ _ | exact (hv _ _).neg

theorem rowD_add (u v : SpatialPoint → RV) (j : Fin 3) (z : SpatialPoint)
    (hu : ∀ r k, DifferentiableAt ℝ (fun q => u q r k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => u q + v q) j z = rowD u j z + rowD v j z := by
  funext r k
  exact ((KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z (hu r k)).add
    (KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z (hv r k))).deriv

theorem rowD_sum (v : Fin 3 → SpatialPoint → RV) (j : Fin 3) (z : SpatialPoint)
    (hv : ∀ l r k, DifferentiableAt ℝ (fun q => v l q r k) z) :
    rowD (fun q => ∑ l, v l q) j z = ∑ l, rowD (v l) j z := by
  funext r k
  simpa only [rowD, spatialCoordDeriv, Finset.sum_apply] using
    (HasDerivAt.sum (u := Finset.univ) (fun l _ =>
      KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z (hv l r k))).deriv

theorem inner_derivative (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (j : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    rowD (fun q => rowsOf (literalH d f q)) j z =
      (∑ l : Fin 3, principal l (rowD (rowD (fun q => rowsOf (f q)) l) j z)) +
      (pot (coeffD (connectionAt d) j z) (coeffD (higgsAt d) j z) (rowsOf (f z)) +
       pot (connectionAt d z) (higgsAt d z) (rowD (fun q => rowsOf (f q)) j z)) := by
  let v : SpatialPoint → RV := fun q => rowsOf (f q)
  have hv (r : Fin 8) (k : Fin 3) : DifferentiableAt ℝ (fun q => v q r k) z :=
    ((row_component_smooth f hf r k).contDiffAt
      (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hDv (l : Fin 3) (r : Fin 8) (k : Fin 3) :
      DifferentiableAt ℝ (fun q => rowD v l q r k) z :=
    ((coordinate_smooth _ (row_component_smooth f hf r k) l).contDiffAt
      (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hpr (l : Fin 3) (r : Fin 8) (k : Fin 3) :=
    principal_differentiable (rowD v l) l z (hDv l) r k
  have hA (i : Fin 4) (k : Fin 3) :
      DifferentiableAt ℝ (fun q => connectionAt d q i k) z :=
    ((KerRealA1SmoothPotential846.backgroundA_smooth d hs.1 i k).contDiffAt
      (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hP (i : Fin 4) (k : Fin 3) :
      DifferentiableAt ℝ (fun q => higgsAt d q i k) z :=
    ((KerRealA1SmoothPotential846.backgroundP_smooth d hs.1 i k).contDiffAt
      (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have heq : (fun q => rowsOf (literalH d f q)) =
      (fun q => (∑ l : Fin 3, principal l (rowD v l q)) +
        pot (connectionAt d q) (higgsAt d q) (v q)) := by
    funext q
    exact first_order_unconditional d f q
  rw [heq, rowD_add]
  · rw [rowD_sum]
    · simp only [rowD_principal]
      rw [KerRealPotentialLeibniz874.original_potential_coordinate_leibniz d hs f hf j z hz]
    · exact hpr
  · intro r k
    simpa only [Finset.sum_apply] using
      (DifferentiableAt.sum (u := Finset.univ) (fun l _ => hpr l r k))
  · exact pot_differentiable _ _ _ z hA hP hv

end KerRealNestedOperatorCompletion880
