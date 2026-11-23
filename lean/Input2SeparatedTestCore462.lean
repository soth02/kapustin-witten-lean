import Input2SeparatedTest433

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff

namespace Input2SeparatedTestCore462

theorem separated_test_mem_core (ξ τ : ℝ → ℝ) (G : Euc3 → CValue) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξs : tsupport ξ ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (hG : ContDiffOn ℝ ∞ G {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2})
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x) :
    ∃ hi : MemLp (fun n : Sphere3 =>
        (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3)) 2
        ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      hi.toLp (fun n : Sphere3 =>
        (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3)) ∈ C := by
  obtain ⟨⟨hsm, hsupp⟩, -⟩ :=
    Input2SeparatedTest433.separated_test_admissible ξ τ G hξ hξs hδ hδξ hτ hτ0 hτ1 hG
  have hi := Input2AngularCoreSubmodule336.smooth_restriction_memLp _ hsm
  exact ⟨hi, (hC _).mpr ⟨_, ⟨hsm, hsupp⟩, hi, rfl⟩⟩

end Input2SeparatedTestCore462
