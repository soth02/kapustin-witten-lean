import KerRealPotentialProductCompletion877
import Mathlib.Analysis.Calculus.Deriv.Pi
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWOperatorConjugation KWPrincipalSymbol
open KerRealFirstOrderDictionary870
open scoped ContDiff Topology
namespace KerRealNestedOperatorCompletion880

theorem first_order_unconditional (d : Data) (f : KWJoinObjects796.Field)
    (z : SpatialPoint) :
    rowsOf (literalH d f z) =
      (∑ j : Fin 3, principal j (rowD (fun q => rowsOf (f q)) j z)) +
        pot (connectionAt d z) (higgsAt d z) (rowsOf (f z)) := by
  rw [literal_rows]
  have hv := decoded_values f z
  have ha := congrArg Prod.fst hv
  have hb := congrArg Prod.snd hv
  dsimp only at ha hb
  rw [ha, hb]
  have hja := decoded_jets f z 0
  have hjb := decoded_jets f z 1
  simp only [ite_true, ite_false, one_ne_zero] at hja hjb
  rw [hja, hjb]
  exact KerRealFirstOrderCompletion872.finite_dictionary _ _ _ _

set_option maxHeartbeats 600000 in
theorem principal_formula (j : Fin 3) (v : RV) :
    principal j v =
      (![![v 1,-v 0,-v 7,v 6,v 5,-v 4,-v 3,v 2],
         ![v 2,v 7,-v 0,-v 5,v 6,v 3,-v 4,-v 1],
         ![v 3,-v 6,v 5,-v 0,v 7,-v 2,v 1,-v 4]] : Fin 3 → RV) j := by
  funext r k
  fin_cases j <;> fin_cases r <;>
    simp [principal, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
      linearB, linearG, gaugeS, cov, hodge,
      KerRealFirstOrderCompletion872.zero_bracket,
      KerRealFirstOrderCompletion872.bracket_zero,
      KerRealFirstOrderCompletion872.index_a3,
      KerRealFirstOrderCompletion872.index_b3,
      Matrix.vecHead, Matrix.vecTail] <;> ring

theorem principal_add (j : Fin 3) (v w : RV) :
    principal j (v+w) = principal j v + principal j w := by
  funext r k
  fin_cases j <;> fin_cases r <;> simp [principal_formula, neg_add, add_comm]

theorem principal_sum (j : Fin 3) (v : Fin 3 → RV) :
    principal j (∑ l, v l) = ∑ l, principal j (v l) := by
  simp [Fin.sum_univ_succ, principal_add]

theorem rowD_principal (v : SpatialPoint → RV) (i j : Fin 3) (z : SpatialPoint) :
    rowD (fun q => principal i (v q)) j z = principal i (rowD v j z) := by
  funext r k
  fin_cases i <;> fin_cases r <;>
    simp [rowD, spatialCoordDeriv, principal_formula, deriv_neg]

theorem spatialH_open : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem coordinate_eq_fderiv (F : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hF : DifferentiableAt ℝ F z) :
    spatialCoordDeriv F z j = fderiv ℝ F z (Pi.single j 1) := by
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (z j)
    (hasDerivAt_update z j (z j)) (by simp)).deriv

theorem coordinate_smooth (F : SpatialPoint → ℝ)
    (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F spatialH) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => spatialCoordDeriv F z j) spatialH := by
  have hh := (contDiffOn_infty_iff_fderiv_of_isOpen spatialH_open).mp hF
  apply (hh.2.clm_apply (contDiffOn_const (c := Pi.single j (1 : ℝ)))).congr
  intro z hz
  exact coordinate_eq_fderiv F z j
    ((hF.contDiffAt (spatialH_open.mem_nhds hz)).differentiableAt (by simp))

theorem row_component_smooth (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (r : Fin 8) (k : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => rowsOf (f q) r k) spatialH := by
  have hc := (contDiffOn_piLp (2 : ENNReal)).mp hf
  unfold rowsOf
  split_ifs <;> exact hc _

end KerRealNestedOperatorCompletion880
