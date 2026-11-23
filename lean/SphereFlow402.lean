import SphereMeasure1417
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.CompactOpen

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Metric

namespace Input2PolarRotation402

theorem polar_rotation_sphere_flow
    (R : ℝ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (h2 : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), R θ x (2 : Fin 3) = x (2 : Fin 3))
    (hadd : ∀ (θ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), R (θ + φ) x = R θ (R φ x))
    (hper : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), R (θ + 2 * Real.pi) x = R θ x)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin 3), R 0 x = x)
    (hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => R p.1 p.2)) :
    ∃ ρ : ℝ → C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ (θ : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (ρ θ n : EuclideanSpace ℝ (Fin 3)) = R θ (n : EuclideanSpace ℝ (Fin 3))) ∧
      Continuous ρ ∧
      (∀ θ : ℝ, MeasurePreserving (ρ θ)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})) ∧
      (∀ (θ φ : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ρ (θ + φ) n = ρ θ (ρ φ n)) ∧
      (∀ (θ φ : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ρ (θ + φ) n = ρ φ (ρ θ n)) ∧
      (∀ (θ : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ρ (θ + 2 * Real.pi) n = ρ θ n) ∧
      (∀ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ρ 0 n = n) := by
  let X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let f : ℝ × X → X := fun p => SphereMeasure1417.sphereMap (R p.1) p.2
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    exact hcont.comp (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))
  let F : C(ℝ × X, X) := ⟨f, hf⟩
  refine ⟨F.curry, ?_, F.curry.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ n
    rfl
  · intro θ
    apply SphereMeasure1417.toSphere_restrict_measurePreserving (R θ) (F.curry θ)
      (fun _ => rfl)
    · exact isOpen_lt continuous_const
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val) |>.measurableSet
    · ext n
      change (0 < R θ (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) ↔
        (0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3))
      rw [h2]
  · intro θ φ n
    apply Subtype.ext
    exact hadd θ φ n
  · intro θ φ n
    apply Subtype.ext
    change R (θ + φ) (n : EuclideanSpace ℝ (Fin 3)) = R φ (R θ n)
    rw [add_comm θ φ, hadd]
  · intro θ n
    apply Subtype.ext
    exact hper θ n
  · intro n
    apply Subtype.ext
    exact hzero n

theorem sigmaPlus_instances :
    R1Space (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
      {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}).InnerRegularCompactLTTop ∧
    IsLocallyFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
      {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Input2PolarRotation402
