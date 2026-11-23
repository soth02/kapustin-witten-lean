import Input2AngularCoreSubmodule336
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
namespace Input2SphereScalarSmoothApprox341

theorem uniform_ambient_real_smooth_approx
    (g : Sphere3 → ℝ) (hg : Continuous g) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Euc3 → ℝ, ContDiff ℝ ∞ F ∧
      ∀ n : Sphere3, |F (n : Euc3) - g n| < ε := by
  haveI : CompactSpace Sphere3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  let A : Subalgebra ℝ C(Sphere3, ℝ) :=
    { carrier := {s : C(Sphere3, ℝ) |
        ∃ F : Euc3 → ℝ, ContDiff ℝ ∞ F ∧ ∀ n : Sphere3, s n = F (n : Euc3)}
      mul_mem' := by
        rintro s₁ s₂ ⟨F₁, hF₁, hs₁⟩ ⟨F₂, hF₂, hs₂⟩
        refine ⟨fun q => F₁ q * F₂ q, hF₁.mul hF₂, fun n => ?_⟩
        change s₁ n * s₂ n = F₁ (n : Euc3) * F₂ (n : Euc3)
        rw [hs₁ n, hs₂ n]
      one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      add_mem' := by
        rintro s₁ s₂ ⟨F₁, hF₁, hs₁⟩ ⟨F₂, hF₂, hs₂⟩
        refine ⟨fun q => F₁ q + F₂ q, hF₁.add hF₂, fun n => ?_⟩
        change s₁ n + s₂ n = F₁ (n : Euc3) + F₂ (n : Euc3)
        rw [hs₁ n, hs₂ n]
      zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      algebraMap_mem' := fun r =>
        ⟨fun _ => r, contDiff_const, fun n => by
          change (algebraMap ℝ C(Sphere3, ℝ) r) n = r
          simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hj : ∃ j : Fin 3, (x : Euc3) j ≠ (y : Euc3) j := by
      by_contra h
      push_neg at h
      exact hxy (Subtype.ext (funext h))
    obtain ⟨j, hj⟩ := hj
    have hcoord_cont : Continuous (fun n : Sphere3 => (n : Euc3) j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).comp continuous_subtype_val
    have hcoord_smooth : ContDiff ℝ ∞ (fun q : Euc3 => q j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    let coord : C(Sphere3, ℝ) := ⟨fun n : Sphere3 => (n : Euc3) j, hcoord_cont⟩
    have hcoord_mem : coord ∈ A := ⟨fun q : Euc3 => q j, hcoord_smooth, fun _ => rfl⟩
    exact ⟨(coord : Sphere3 → ℝ), ⟨coord, hcoord_mem, rfl⟩, hj⟩
  obtain ⟨⟨s, hsA⟩, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep g hg ε hε
  rcases hsA with ⟨F, hF, hs⟩
  refine ⟨F, hF, fun n => ?_⟩
  have hn : ‖s n - g n‖ < ε := happrox n
  rwa [hs n, Real.norm_eq_abs] at hn

end Input2SphereScalarSmoothApprox341
