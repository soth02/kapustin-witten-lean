import WeakCliffordVectors
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWActualWeakForce
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EuclideanCoordinates
open KWA3ConstantPrincipalRows KWWeakClifford MeasureTheory Set
open scoped ENNReal ContDiff

abbrev Rows := Fin 8→Fin 3→ℝ

def rowsLinear : Rows→ₗ[ℝ]EuclideanRows where
  toFun := rowsPack
  map_add' u v := by ext a;rfl
  map_smul' c v := by ext a;rfl

def rowsMap : Rows→L[ℝ]EuclideanRows := rowsLinear.toContinuousLinearMap

def quadraticC : ℝ := ‖rowsMap‖*‖KWA2QuadraticAlgebra.bilinear‖*‖coordinateState‖^2

theorem quadraticC_nonneg : 0≤quadraticC := by unfold quadraticC;positivity

theorem field_state_bound (v : Correction) (p : Point) :
    ‖correctionValue v p‖≤‖coordinateState‖*‖fieldVector v p‖ := by
  simpa only [fieldVector,coordinateState_euclideanState] using
    coordinateState.le_opNorm (fieldVector v p)

theorem actual_force_bound (B v : Correction) (p : Point) :
    ‖actualForce B v p‖≤quadraticC*‖fieldVector v p‖^2+
      (‖rowsMap‖*‖physicalCoefficient B p‖*‖coordinateState‖)*‖fieldVector v p‖+
      ‖rowsMap‖*‖physicalForcing B p‖ := by
  let w := correctionValue v p
  have hV := (physicalCoefficient B p).le_opNorm w
  have hQ := KWA2QuadraticAlgebra.bilinear_bound w w
  have hw := field_state_bound v p
  change ‖w‖≤‖coordinateState‖*‖fieldVector v p‖ at hw
  calc
    _=‖rowsMap (physicalCoefficient B p w+KWA2QuadraticAlgebra.bilinear w w+physicalForcing B p)‖ := by
      simp only [actualForce,norm_neg];rfl
    _≤‖rowsMap‖*‖physicalCoefficient B p w+KWA2QuadraticAlgebra.bilinear w w+physicalForcing B p‖ :=
      rowsMap.le_opNorm _
    _≤‖rowsMap‖*((‖physicalCoefficient B p‖*‖w‖+
        ‖KWA2QuadraticAlgebra.bilinear‖*‖w‖*‖w‖)+‖physicalForcing B p‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add_right
        ((norm_add_le _ _).trans (add_le_add hV hQ)) _)
    _≤‖rowsMap‖*((‖physicalCoefficient B p‖*(‖coordinateState‖*‖fieldVector v p‖)+
        ‖KWA2QuadraticAlgebra.bilinear‖*(‖coordinateState‖*‖fieldVector v p‖)*
          (‖coordinateState‖*‖fieldVector v p‖))+‖physicalForcing B p‖) := by
      gcongr
    _=_ := by unfold quadraticC;ring

theorem compact_force_bound (B : Correction) (K : Set Point) (hK : IsCompact K)
    (hV : ContinuousOn (physicalCoefficient B) K)
    (hF : ContinuousOn (physicalForcing B) K) :
    ∃M T : ℝ,0≤M∧0≤T∧∀v : Correction,∀p∈K,
      ‖actualForce B v p‖≤quadraticC*‖fieldVector v p‖^2+M*‖fieldVector v p‖+T := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hV
  obtain ⟨T,hT⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨‖rowsMap‖ * |M| * ‖coordinateState‖,‖rowsMap‖ * |T|,by positivity,by positivity,?_⟩
  intro v p hp
  apply (actual_force_bound B v p).trans
  have hMp := (hM p hp).trans (le_abs_self M)
  have hTp := (hT p hp).trans (le_abs_self T)
  gcongr

end KWActualWeakForce
