import A3PhysicalLocalSmallness
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace KWA3EuclideanCoordinates
open KWTargetPerturbation KWTargetEnergy KWA2CoreL4
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

abbrev FieldIndex := Bool × Fin 4 × Fin 3
abbrev EuclideanState := EuclideanSpace ℝ FieldIndex

/-- All 24 physical components, with the same coordinates and Euclidean norm. -/
def euclideanStateLinear : State →ₗ[ℝ] EuclideanState where
  toFun v := (WithLp.equiv 2 (FieldIndex → ℝ)).symm
    (fun i => if i.1 then v.1 i.2.1 i.2.2 else v.2 i.2.1 i.2.2)
  map_add' u v := by ext ⟨b,i,k⟩; cases b <;> rfl
  map_smul' c v := by ext ⟨b,i,k⟩; cases b <;> rfl

def euclideanState : State →L[ℝ] EuclideanState :=
  euclideanStateLinear.toContinuousLinearMap

@[simp] theorem euclideanState_apply (v : State) (i : FieldIndex) :
    euclideanState v i = if i.1 then v.1 i.2.1 i.2.2 else v.2 i.2.1 i.2.2 := rfl

/-- The reverse conversion changes no physical components. -/
def coordinateStateLinear : EuclideanState →ₗ[ℝ] State where
  toFun v := (fun i k => v (true,i,k),fun i k => v (false,i,k))
  map_add' u v := by rfl
  map_smul' c v := by rfl

def coordinateState : EuclideanState →L[ℝ] State :=
  coordinateStateLinear.toContinuousLinearMap

@[simp] theorem coordinateState_euclideanState (v : State) :
    coordinateState (euclideanState v) = v := by rfl

@[simp] theorem euclideanState_coordinateState (v : EuclideanState) :
    euclideanState (coordinateState v) = v := by
  ext ⟨b,i,k⟩; cases b <;> rfl

theorem euclideanState_injective : Function.Injective euclideanState :=
  Function.LeftInverse.injective coordinateState_euclideanState

theorem euclideanState_component_bound (v : State) (i : FieldIndex) :
    ‖euclideanState v i‖ ≤ ‖v‖ := by
  rcases i with ⟨b,i,k⟩
  cases b
  · exact (norm_le_pi_norm (v.2 i) k).trans
      ((norm_le_pi_norm v.2 i).trans (norm_snd_le v))
  · exact (norm_le_pi_norm (v.1 i) k).trans
      ((norm_le_pi_norm v.1 i).trans (norm_fst_le v))

/-- The full Euclidean field norm costs at most sqrt(24) relative to
the existing maximum-component norm. -/
theorem euclideanState_norm_bound (v : State) :
    ‖euclideanState v‖ ≤ Real.sqrt 24 * ‖v‖ := by
  have hsum : ‖euclideanState v‖ ^ 2 ≤ 24 * ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : FieldIndex, ‖euclideanState v i‖ ^ 2 ≤
          ∑ _i : FieldIndex, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (euclideanState_component_bound v i) 2
      _ = 24 * ‖v‖ ^ 2 := by simp [FieldIndex]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)
  have hp : 0 ≤ Real.sqrt 24 * ‖v‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖euclideanState v‖ - Real.sqrt 24 * ‖v‖)]

/-- A physical Euclidean ball expressed on the original coordinate carrier.
The underlying measure is not changed or pushed forward. -/
def euclideanBall (p : Point) (r : ℝ) : Set Point :=
  {q | ‖(WithLp.equiv 2 Point).symm (q-p)‖ < r}

theorem euclideanBall_subset_ball (p : Point) (r : ℝ) :
    euclideanBall p r ⊆ ball p r := by
  intro q hq
  rw [mem_ball,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg ((WithLp.equiv 2 Point).symm (q-p)))).mpr
    (fun i => PiLp.norm_apply_le ((WithLp.equiv 2 Point).symm (q-p)) i) |>.trans_lt hq

end KWA3EuclideanCoordinates
