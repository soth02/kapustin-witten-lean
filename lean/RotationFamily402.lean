import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

namespace Input2PolarRotation402

/-! Module-unique namespace for the auxiliary construction (avoids helper-name clashes with
other modules in the planner namespace `Input2PolarRotation402`). -/
namespace RotationFamily402Aux

/-! Auxiliary construction (proof infrastructure for `polar_rotation_isometries`).
The rotation by angle `θ` about the third coordinate axis of `EuclideanSpace ℝ (Fin 3)`,
given by its coordinate formula. -/

/-- Coordinate formula of the rotation by `θ` about the third axis. -/
noncomputable def rotFun (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

theorem rotFun_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotFun θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl

theorem rotFun_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotFun θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

theorem rotFun_apply_two (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotFun θ x 2 = x 2 := rfl

/-- Two vectors of `EuclideanSpace ℝ (Fin 3)` with the same three coordinates are equal. -/
theorem ext3 {x y : EuclideanSpace ℝ (Fin 3)} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The coordinate formula is linear. -/
noncomputable def rotLin (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := rotFun θ
  map_add' x y := by
    apply ext3 <;>
      simp only [rotFun_apply_zero, rotFun_apply_one, rotFun_apply_two, PiLp.add_apply] <;> ring
  map_smul' c x := by
    apply ext3 <;>
      simp only [rotFun_apply_zero, rotFun_apply_one, rotFun_apply_two, PiLp.smul_apply,
        smul_eq_mul, RingHom.id_apply] <;> ring

/-- Norm preservation, from `cos θ ^ 2 + sin θ ^ 2 = 1`. -/
theorem norm_rotFun (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖rotFun θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotFun_apply_zero, rotFun_apply_one,
    rotFun_apply_two]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- The rotation as a linear isometry. -/
noncomputable def rotIsom (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { rotLin θ with norm_map' := norm_rotFun θ }

/-- The rotation as a linear isometry equivalence (finite dimension, equal dimensions). -/
noncomputable def rot (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (rotIsom θ).toLinearIsometryEquiv rfl

theorem rot_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : rot θ x = rotFun θ x := rfl

theorem continuous_coord (i : Fin 3) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
  (continuous_apply i).comp
    ((PiLp.continuous_equiv (p := 2) (β := fun _ : Fin 3 => ℝ)).comp continuous_snd)

end RotationFamily402Aux

open RotationFamily402Aux

theorem polar_rotation_isometries :
    ∃ R : ℝ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        R θ x (0 : Fin 3) = Real.cos θ * x (0 : Fin 3) - Real.sin θ * x (1 : Fin 3) ∧
        R θ x (1 : Fin 3) = Real.sin θ * x (0 : Fin 3) + Real.cos θ * x (1 : Fin 3) ∧
        R θ x (2 : Fin 3) = x (2 : Fin 3)) ∧
      (∀ (θ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), R (θ + φ) x = R θ (R φ x)) ∧
      (∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), R (θ + 2 * Real.pi) x = R θ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), R 0 x = x) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => R p.1 p.2) := by
  refine ⟨rot, fun θ x => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro θ φ x
    apply ext3 <;>
      simp only [rot_apply, rotFun_apply_zero, rotFun_apply_one, rotFun_apply_two,
        Real.cos_add, Real.sin_add] <;> ring
  · intro θ x
    apply ext3 <;>
      simp only [rot_apply, rotFun_apply_zero, rotFun_apply_one, rotFun_apply_two,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro x
    apply ext3 <;>
      simp only [rot_apply, rotFun_apply_zero, rotFun_apply_one, rotFun_apply_two,
        Real.cos_zero, Real.sin_zero] <;> ring
  · show Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
          Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1, p.2 2]
    refine (PiLp.continuous_equiv_symm (p := 2) (β := fun _ : Fin 3 => ℝ)).comp ?_
    refine Continuous.matrixVecCons ?_
      (Continuous.matrixVecCons ?_ (Continuous.matrixVecCons ?_ continuous_const))
    · exact ((Real.continuous_cos.comp continuous_fst).mul (continuous_coord 0)).sub
        ((Real.continuous_sin.comp continuous_fst).mul (continuous_coord 1))
    · exact ((Real.continuous_sin.comp continuous_fst).mul (continuous_coord 0)).add
        ((Real.continuous_cos.comp continuous_fst).mul (continuous_coord 1))
    · exact continuous_coord 2

end Input2PolarRotation402
