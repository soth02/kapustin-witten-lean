import CirclePairing1416

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Interval InnerProductSpace

namespace CirclePairing1416
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem project_smul (U : ℝ → H →L[ℂ] H) (k : ℤ) (c : ℂ) (x : H) :
    project U k (c • x) = c • project U k x := by
  unfold project
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  change phase (-k) s • U s (c • x) = c • (phase (-k) s • U s x)
  rw [map_smul, smul_comm]

theorem deficiency_plus (U : ℝ → H →L[ℂ] H)
    (hc : ∀ x, Continuous (fun s => U s x))
    (hd : ∀ s a b, ⟪U s a, b⟫_ℂ = ⟪a, U (-s) b⟫_ℂ)
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C)
    (hp : ∀ s u, (u : H) ∈ C → U s u ∈ C)
    (hb : ∀ s (u : C), (B ⟨U s u, hp s u u.property⟩ : H) = U s (B u))
    (x : H) (hxy : Pairing C B x (Complex.I • x)) (k : ℤ) :
    Pairing C B (project U k x) (Complex.I • project U k x) := by
  have h := pairing_project U hc hd C B hp hb x (Complex.I • x) hxy k
  rwa [project_smul] at h

theorem deficiency_minus (U : ℝ → H →L[ℂ] H)
    (hc : ∀ x, Continuous (fun s => U s x))
    (hd : ∀ s a b, ⟪U s a, b⟫_ℂ = ⟪a, U (-s) b⟫_ℂ)
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C)
    (hp : ∀ s u, (u : H) ∈ C → U s u ∈ C)
    (hb : ∀ s (u : C), (B ⟨U s u, hp s u u.property⟩ : H) = U s (B u))
    (x : H) (hxy : Pairing C B x ((-Complex.I) • x)) (k : ℤ) :
    Pairing C B (project U k x) ((-Complex.I) • project U k x) := by
  have h := pairing_project U hc hd C B hp hb x ((-Complex.I) • x) hxy k
  rwa [project_smul] at h

end CirclePairing1416
